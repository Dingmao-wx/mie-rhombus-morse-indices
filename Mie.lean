import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# Rhombic equilibria for four planar particles

The shape coordinate u is the squared short diagonal divided by the squared side.
The exponents of the physical interaction are P = 2(C - 1) and Q = 2(B - 1).
The main results are general_mie, hessian_iff, original, original_hessian and
four_mode_bound. The last lines audit their logical dependencies.
-/

open Set Filter Topology
noncomputable section
namespace Mie
set_option maxHeartbeats 800000

/-! ## Power secants and a strict trapezoid bound -/

section Secants
variable {B C k u v x y h : ℝ}

/-- Powers on squared distances, and their logarithmic force derivative. -/
def powN (B u : ℝ) := u ^ (-B)
def stiff (B C k u : ℝ) := C * powN C u - B * k * powN B u
def ratio (B C u : ℝ) := (1 + powN C u) / (1 + powN B u)
def chord (B C u v : ℝ) := (powN C u - powN C v) / (powN B u - powN B v)
def grad (B C u : ℝ) := C/B * u ^ (B-C)

lemma pp (B : ℝ) (hu : 0 < u) : 0 < powN B u := Real.rpow_pos_of_pos hu _
lemma pd (B : ℝ) (hu : 0 < u) :
    HasDerivAt (powN B) (-(B * powN B u / u)) u := by
  unfold powN
  convert Real.hasDerivAt_rpow_const (p := -B) (.inl hu.ne') using 1
  rw [Real.rpow_sub_one hu.ne']
  ring

lemma chord_bounds (hb : 0 < B) (hc : B < C) (hu : 0 < u) (huv : u < v) :
    grad B C v < chord B C u v ∧ chord B C u v < grad B C u := by
  have pos : ∀ z ∈ Icc u v, 0 < z := fun _ hz => hu.trans_le hz.1
  obtain ⟨z, hz, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (powN C) (fun t => -(C * powN C t / t)) huv
    (fun t ht => (pd C (pos t ht)).continuousAt.continuousWithinAt)
    (fun t ht => pd C (pos t (Ioo_subset_Icc_self ht)))
    (powN B) (fun t => -(B * powN B t / t))
    (fun t ht => (pd B (pos t ht)).continuousAt.continuousWithinAt)
    (fun t ht => pd B (pos t (Ioo_subset_Icc_self ht)))
  have hz0 := hu.trans hz.1
  have hden : 0 < powN B u - powN B v :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg hu huv (neg_neg_of_pos hb))
  have hzb := pp B hz0
  have eq : chord B C u v = grad B C z := by
    unfold chord grad
    rw [show B-C = -C - -B by ring, Real.rpow_sub hz0]
    change _ = C/B * (powN C z / powN B z)
    field_simp at he ⊢
    linarith only [he.resolve_right hz0.ne']
  rw [eq]
  exact ⟨mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hz0 hz.2 (sub_neg.mpr hc))
           (div_pos (hb.trans hc) hb),
         mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hu hz.1 (sub_neg.mpr hc))
           (div_pos (hb.trans hc) hb)⟩

lemma tangent (hh : 1 < h) (hy : 0 < y) (hyx : y < x) :
    x^h - y^h < (x-y) * (h * x^(h-1)) := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ h)
    (fun t => h * t ^ (h-1)) hyx
    (fun t ht => (Real.continuousAt_rpow_const t h (.inr (by linarith))).continuousWithinAt)
    (fun t _ => Real.hasDerivAt_rpow_const (.inr hh.le))
  have hl := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (hy.trans hz.1).le hz.2 (sub_pos.mpr hh)) (show 0 < h by linarith)
  rw [he] at hl
  rw [mul_comm (x-y)]
  exact (div_lt_iff₀ (sub_pos.mpr hyx)).mp hl

lemma trapezoid (hh : 2 < h) (hy : 0 < y) (hyx : y < x) :
    2 * (x^h - y^h) < h * (x-y) * (x^(h-1) + y^(h-1)) := by
  let g := fun t : ℝ => h * (t-y) * (t^(h-1) + y^(h-1)) - 2 * (t^h - y^h)
  have dg : ∀ t : ℝ, 0 < t → HasDerivAt g
      (h * ((t-y) * ((h-1) * t^(h-1-1)) - (t^(h-1) - y^(h-1)))) t := by
    intro t ht
    have p := Real.hasDerivAt_rpow_const (p:=h-1) (.inl ht.ne')
    have q := Real.hasDerivAt_rpow_const (p:=h) (.inl ht.ne')
    unfold g
    convert ((((hasDerivAt_id' t).sub_const y).const_mul h).mul
      (p.add_const (y^(h-1)))).sub ((q.sub_const (y^h)).const_mul 2) using 1
    ring
  have mono : StrictMonoOn g (Icc y x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (dg t (hy.trans_le ht.1)).continuousAt.continuousWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(dg t (hy.trans ht.1)).deriv]
    exact mul_pos (by linarith) (sub_pos.mpr (tangent (by linarith) hy ht.1))
  have cmp := mono (left_mem_Icc.mpr hyx.le) (right_mem_Icc.mpr hyx.le) hyx
  simpa [g, sub_pos] using cmp

end Secants

/-! ## The weighted endpoint inequality -/

section Sign
variable {B C k u v x y h : ℝ}

def weight (B u : ℝ) := u ^ (-B/2)

lemma wsq (B : ℝ) (hu : 0 < u) : weight B u ^ 2 = powN B u := by
  unfold weight powN
  rw [← Real.rpow_mul_natCast hu.le]
  norm_num

lemma wh (C : ℝ) (hb : 0 < B) (hu : 0 < u) :
    weight B u ^ (2*C/B) = powN C u := by
  unfold weight powN
  rw [← Real.rpow_mul hu.le]
  congr 1
  field_simp
  ring

lemma stiff_eq (C k : ℝ) (hb : 0 < B) (hu : 0 < u) :
    stiff B C k u = (grad B C u - k) * (B * powN B u) := by
  unfold stiff grad
  rw [show B-C = -C - -B by ring, Real.rpow_sub hu]
  change _ = (C/B * (powN C u / powN B u) - k) * _
  have := pp B hu
  field_simp
  ring

lemma trap_bound (hb : 0 < B) (hc : B < C) (hu : 0 < u) (huv : u < v)
    (hk : k = chord B C u v) :
    0 < stiff B C k u / weight B u + stiff B C k v / weight B v := by
  have hv := hu.trans huv
  have hx : 0 < weight B u := Real.rpow_pos_of_pos hu _
  have hy : 0 < weight B v := Real.rpow_pos_of_pos hv _
  have hxy : weight B v < weight B u :=
    Real.rpow_lt_rpow_of_neg hu huv (by linarith)
  have hh : 2 < 2*C/B := (lt_div_iff₀ hb).mpr (by linarith)
  have e := trapezoid hh hy hxy
  rw [Real.rpow_sub_one hx.ne', Real.rpow_sub_one hy.ne', wh C hb hu, wh C hb hv] at e
  have hden : 0 < powN B u - powN B v :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg hu huv (neg_neg_of_pos hb))
  have eq := (eq_div_iff hden.ne').mp hk
  rw [← eq, ← wsq B hu, ← wsq B hv,
      sq_sub_sq, mul_left_comm (2:ℝ), mul_comm (weight B u + weight B v)] at e
  have en : 2 * k * (weight B u + weight B v) <
      2*C/B * (powN C u / weight B u + powN C v / weight B v) := by
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hxy.le)
    linarith only [e]
  unfold stiff
  rw [← wsq B hu, ← wsq B hv]
  field_simp at en ⊢
  rw [lt_div_iff₀ (by positivity)] at en
  linarith only [en]

lemma weighted {A D U V : ℝ} (hu : 0 < u) (huv : u < v) (hx : 0 < x) (hy : 0 < y)
    (hxy : y < x) (hxl : x ≤ 1) (hD : D < 0) (ht : 0 < A/x + D/y)
    (e : x^2 = U) (f : y^2 = V) :
    0 < (1+V)*A/u + (1+U)*D/v := by
  subst U V
  have hv := hu.trans huv
  have h1 : 0 < 1 - x*y := sub_pos.mpr (by nlinarith [mul_le_mul_of_nonneg_right hxl hy.le])
  have h2 : y * (1+x^2) < x * (1+y^2) := by
    nlinarith only [mul_pos (sub_pos.mpr hxy) h1]
  have h3 : y * (1+x^2) / v < x * (1+y^2) / u := by
    exact (div_lt_div_of_pos_right h2 hv).trans
      (div_lt_div_of_pos_left (by positivity) hu huv)
  have hp := mul_pos (show 0 < x*(1+y^2)/u by positivity) ht
  have hq := mul_lt_mul_of_neg_right h3 (div_neg_of_neg_of_pos hD hy)
  have hi := add_pos hp (sub_pos.mpr hq)
  convert hi using 1
  field_simp
  ring

def test (B C k u v : ℝ) :=
  (1 + powN B v)*stiff B C k u/u + (1 + powN B u)*stiff B C k v/v

theorem test_pos (hb : 0 < B) (hc : B < C) (hu : 1 ≤ u) (huv : u < v)
    (hk : k = chord B C u v) : 0 < test B C k u v := by
  have hu0 : 0 < u := by linarith
  have hv := hu0.trans huv
  have hl := (chord_bounds hb hc hu0 huv).1
  rw [← hk] at hl
  have hd : stiff B C k v < 0 := by
    rw [stiff_eq C k hb hv]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hl) (mul_pos hb (pp B hv))
  exact weighted hu0 huv (Real.rpow_pos_of_pos hu0 _) (Real.rpow_pos_of_pos hv _)
    (Real.rpow_lt_rpow_of_neg hu0 huv (by linarith : -B/2 < 0))
    (Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith)) hd
    (trap_bound hb hc hu0 huv hk) (wsq B hu0) (wsq B hv)

end Sign

/-! ## Monotonicity and continuity at the square -/

section Branch
variable {B C k u v x y h : ℝ}

def cut (B C u : ℝ) : ℝ :=
  if u < 2 then chord B C u (4-u) else grad B C u
def level (B C u : ℝ) := (1 + powN B (4-u)) * cut B C u - (1 + powN C (4-u))
def delta (B C : ℝ) : ℝ := C * (1 + (2:ℝ)^B) - B * (1 + (2:ℝ)^C)

lemma cut_lt (B C : ℝ) (hu : u < 2) : cut B C u = chord B C u (4-u) := if_pos hu

lemma level_alg {U V M N : ℝ} (hu : 0 < u) (hv : 0 < v) (hd : 0 < U - V)
    (hk : k = (M-N)/(U-V)) :
    (B * V / v) * k + (1+V) *
    (((-(C*M/u) - C*N/v) * (U-V) - (M-N) * (-(B*U/u) - B*V/v)) / (U-V)^2)
      - C*N/v =
    -(((1+V)*(C*M-B*k*U)/u + (1+U)*(C*N-B*k*V)/v) / (U-V)) := by
  have he := (eq_div_iff hd.ne').mp hk
  rw [← he]
  field_simp
  ring

lemma pdv (B : ℝ) (hv : 0 < 4-u) :
    HasDerivAt (fun t => powN B (4-t)) (B * powN B (4-u) / (4-u)) u := by
  convert (pd B hv).comp u ((hasDerivAt_id' u).const_sub 4) using 1
  simp

lemma level_deriv (hb : 0 < B) (hu : 0 < u) (hut : u < 2) (C : ℝ) :
    HasDerivAt (level B C)
      (-(test B C (cut B C u) u (4-u) / (powN B u - powN B (4-u)))) u := by
  have hv : 0 < 4-u := by linarith
  have hd : 0 < powN B u - powN B (4-u) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg hu (by linarith : u < 4-u) (neg_neg_of_pos hb))
  have dh := ((pd C hu).sub (pdv C hv)).div ((pd B hu).sub (pdv B hv)) hd.ne'
  have dc := dh.congr_of_eventuallyEq (f₁ := cut B C) (by
    filter_upwards [gt_mem_nhds hut] with z hz
    exact cut_lt B C hz)
  have dl := (((pdv B hv).const_add 1).mul dc).sub ((pdv C hv).const_add 1)
  convert dl using 1
  exact (level_alg hu hv hd (cut_lt B C hut)).symm

lemma cut_bounds (hb : 0 < B) (hc : B < C) (hu : u ∈ Icc (1:ℝ) 2) :
    grad B C (4-u) ≤ cut B C u ∧ cut B C u ≤ grad B C u := by
  rcases hu.2.eq_or_lt with he | hl
  · subst u
    norm_num [cut]
  rw [cut_lt B C hl]
  have h := chord_bounds hb hc (show 0 < u by linarith [hu.1]) (by linarith : u < 4-u)
  exact ⟨h.1.le,h.2.le⟩

lemma cut_end (hb : 0 < B) (hc : B < C) :
    ContinuousWithinAt (cut B C) (Icc 1 2) 2 := by
  have hg : ContinuousAt (grad B C) 2 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inl (by norm_num)))
  have hv : ContinuousAt (fun t => grad B C (4-t)) 2 := by
    have h : ContinuousAt (grad B C) (4-2) := by norm_num; exact hg
    exact h.comp (continuousAt_const.sub continuousAt_id)
  have q : cut B C 2 = grad B C 2 := if_neg (by norm_num)
  unfold ContinuousWithinAt
  rw [q]
  have hh : Tendsto (fun t => grad B C (4-t)) (𝓝[Icc 1 2] 2) (𝓝 (grad B C 2)) := by
    simpa only [show (4:ℝ)-2 = 2 by norm_num] using hv.continuousWithinAt (s:=Icc 1 2) |>.tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh hg.continuousWithinAt
    (by filter_upwards [self_mem_nhdsWithin] with t ht using (cut_bounds hb hc ht).1)
    (by filter_upwards [self_mem_nhdsWithin] with t ht using (cut_bounds hb hc ht).2)

lemma level_cont (hb : 0 < B) (hc : B < C) : ContinuousOn (level B C) (Icc 1 2) := by
  intro t ht
  rcases ht.2.eq_or_lt with h | h
  · subst t
    have pv := fun D : ℝ => (pdv D (show (0:ℝ) < 4-2 by norm_num)).continuousAt.continuousWithinAt
      (s:=Icc 1 2)
    exact ((continuousWithinAt_const.add (pv B)).mul (cut_end hb hc)).sub
      (continuousWithinAt_const.add (pv C))
  exact (level_deriv hb (by linarith [ht.1]) h C).continuousAt.continuousWithinAt

theorem level_anti (hb : 0 < B) (hc : B < C) :
    StrictAntiOn (level B C) (Icc 1 2) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (level_cont hb hc)
  rw [interior_Icc]
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have htv : t < 4-t := by linarith [ht.2]
  rw [(level_deriv hb ht0 ht.2 C).deriv]
  exact neg_neg_of_pos (div_pos (test_pos hb hc ht.1.le htv (cut_lt B C ht.2))
    (sub_pos.mpr (Real.rpow_lt_rpow_of_neg ht0 htv (neg_neg_of_pos hb))))

end Branch

/-! ## Counting the critical shapes -/

section Equil
variable {B C k u v x y h : ℝ}

def balanced (B C k u : ℝ) := k = ratio B C u ∧ k = ratio B C (4-u)

lemma ratio_pos (B C : ℝ) (hu : 0 < u) : 0 < ratio B C u :=
  div_pos (add_pos one_pos (pp C hu)) (add_pos one_pos (pp B hu))

lemma ratio_iff (hu : 0 < u) : k = ratio B C u ↔ k * (1+powN B u) = 1+powN C u :=
  eq_div_iff (add_pos one_pos (pp B hu)).ne'

lemma ratio_small (hc : B < C) (hu : 1 < u) : ratio B C u < 1 := by
  have hu0 : 0 < u := by linarith
  apply (div_lt_one (add_pos one_pos (pp B hu0))).mpr
  exact add_lt_add_left (Real.rpow_lt_rpow_of_exponent_lt hu (neg_lt_neg hc)) _

lemma inside (hc : B < C) (hu : 0 < u) (hut : u ≤ 2)
    (he : balanced B C k u) : 1 < u ∧ 0 < k ∧ k < 1 := by
  have hk : k < 1 := he.2.trans_lt (ratio_small hc (by linarith))
  refine ⟨?_,he.1.symm ▸ ratio_pos B C hu,hk⟩
  have h := (div_lt_one (add_pos one_pos (pp B hu))).mp (he.1.symm.trans_lt hk)
  by_contra! hl
  rcases hl.eq_or_lt with h1 | h1
  · subst u
    simp [powN] at h
  have gt : powN B u < powN C u := Real.rpow_lt_rpow_of_exponent_gt hu h1 (neg_lt_neg hc)
  linarith

lemma off_iff (hb : 0 < B) (hu : 0 < u) (hut : u < 2) :
    balanced B C k u ↔ level B C u = 0 ∧ k = cut B C u := by
  have hv : 0 < 4-u := by linarith
  have hd : 0 < powN B u - powN B (4-u) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg hu (by linarith : u < 4-u) (neg_neg_of_pos hb))
  unfold balanced level
  rw [ratio_iff hu,ratio_iff hv,cut_lt B C hut]
  unfold chord
  constructor
  · rintro ⟨h1,h2⟩
    have e : k = (powN C u - powN C (4-u))/(powN B u - powN B (4-u)) :=
      (eq_div_iff hd.ne').mpr (by linarith only [h1,h2])
    rw [← e]
    exact ⟨by linarith only [h2],rfl⟩
  · rintro ⟨h1,h2⟩
    rw [← h2] at h1
    have he := (eq_div_iff hd.ne').mp h2
    constructor <;> linarith only [he,h1]

lemma square_iff : balanced B C k 2 ↔ k = ratio B C 2 := by
  norm_num [balanced]

lemma level_one (hb : 0 < B) (hc : B < C) : 0 < level B C 1 := by
  have hb3 : powN B 3 < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hb)
  have h3 : powN C 3 < powN B 3 :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg hc)
  unfold level
  rw [cut_lt B C (by norm_num),show (4:ℝ)-1=3 by norm_num]
  unfold chord
  rw [show powN B 1 = 1 by simp [powN],show powN C 1 = 1 by simp [powN]]
  have hp := sub_pos.mpr hb3
  field_simp
  linarith

lemma level_two (hb : 0 < B) (C : ℝ) :
    level B C 2 = delta B C / (B * (2:ℝ)^C) := by
  unfold level delta
  rw [show (4:ℝ)-2=2 by norm_num, show cut B C 2 = grad B C 2 by simp [cut]]
  unfold grad powN
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
    Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  field_simp
  ring

lemma level_neg (hb : 0 < B) (C : ℝ) : level B C 2 < 0 ↔ delta B C < 0 := by
  rw [level_two hb]
  rw [div_lt_iff₀ (by positivity),zero_mul]

def ProperRoot (B C u : ℝ) := u ∈ Ioo (0:ℝ) 2 ∧ ∃ k, balanced B C k u

theorem existence (hb : 0 < B) (hc : B < C) :
    (∃ u, ProperRoot B C u) ↔ delta B C < 0 := by
  constructor
  · rintro ⟨u,⟨hu,ht⟩,k,hk⟩
    have h1 := (inside hc hu ht.le hk).1
    have e := ((off_iff hb hu ht).mp hk).1
    exact (level_neg hb C).mp ((level_anti hb hc ⟨h1.le,ht.le⟩
      (right_mem_Icc.mpr (by norm_num)) ht).trans_eq e)
  intro hd
  have he := (level_neg hb C).mpr hd
  have h1 := level_one hb hc
  obtain ⟨u,hu,ez⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 2)
    (level_cont hb hc) (show (0:ℝ) ∈ Icc (level B C 2) (level B C 1) from ⟨he.le,h1.le⟩)
  have ht : u < 2 := lt_of_le_of_ne hu.2 (by intro e; subst u; linarith)
  have hp : 0 < u := by linarith [hu.1]
  exact ⟨u,⟨hp,ht⟩,cut B C u,(off_iff hb hp ht).mpr ⟨ez,rfl⟩⟩

theorem unique_root (hb : 0 < B) (hc : B < C)
    (hu : ProperRoot B C u) (hv : ProperRoot B C v) : u = v := by
  obtain ⟨⟨hu,ht⟩,k,hk⟩ := hu
  obtain ⟨⟨hv,hs⟩,l,hl⟩ := hv
  exact (level_anti hb hc).injOn ⟨(inside hc hu ht.le hk).1.le,ht.le⟩
    ⟨(inside hc hv hs.le hl).1.le,hs.le⟩
    (((off_iff hb hu ht).mp hk).1.trans ((off_iff hb hv hs).mp hl).1.symm)

end Equil

/-! ## The unique transition on the ray P = 2 Q -/

section Threshold
variable {B C k u v x y h : ℝ}

def rise (x : ℝ) := ((2:ℝ)^x - 1)/x
def gap (x : ℝ) := rise x - (1 + (2:ℝ)^(-(1+x)))/(1+x)

lemma rise_d (hx : 0 < x) :
    HasDerivAt rise ((Real.log 2 * (2:ℝ)^x * x - ((2:ℝ)^x-1))/x^2) x := by
  have he : (fun x : ℝ => (2:ℝ)^x) = (fun x : ℝ => Real.exp (Real.log 2 * x)) :=
    funext fun _ => Real.rpow_def_of_pos (by norm_num) _
  have h : HasDerivAt (fun x : ℝ => (2:ℝ)^x) (Real.log 2 * (2:ℝ)^x) x := by
    rw [he,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    convert ((hasDerivAt_id' x).const_mul (Real.log 2)).exp using 1
    ring
  convert (h.sub_const 1).div (hasDerivAt_id' x) hx.ne' using 1
  simp

lemma rise_mono : StrictMonoOn rise (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun t ht => (rise_d ht).continuousAt.continuousWithinAt
  rw [interior_Ioi]
  intro t ht
  have ht0 : 0 < t := ht
  rw [(rise_d ht0).deriv]
  apply div_pos _ (by positivity)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  have hpos := mul_pos (Real.log_pos (show (1:ℝ)<2 by norm_num)) ht0
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hpos.ne')
  rw [Real.exp_neg,← one_div,lt_div_iff₀ (Real.exp_pos _)] at h
  linarith only [h]

lemma gap_mono : StrictMonoOn gap (Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  apply sub_lt_sub (rise_mono ha hb hab)
  have h : 1 + (2:ℝ)^(-(1+b)) < 1 + (2:ℝ)^(-(1+a)) :=
    add_lt_add_left (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)) _
  exact (div_lt_div_of_pos_right h (show 0 < 1+b by linarith)).trans
    (div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith))

lemma gap_cont : ContinuousOn gap (Ioi 0) := by
  intro t ht
  have hp : 0 < t := ht
  unfold gap
  apply ContinuousWithinAt.sub (rise_d hp).continuousAt.continuousWithinAt
  have h : ContinuousAt (fun t : ℝ => (1 + (2:ℝ)^(-(1+t)))/(1+t)) t := by
    have hg : (1:ℝ)+t ≠ 0 := by positivity
    simp_rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    apply ContinuousAt.div _ _ hg <;> fun_prop
  exact h.continuousWithinAt

lemma gap_half : gap (1/2) < 0 := by
  set z := (2:ℝ)^((1:ℝ)/2) with ez
  have hz : 0 < z := by rw [ez]; positivity
  have hz2 : z^2 = 2 := by
    rw [ez,← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hz3 : 11/8 < z := by nlinarith
  unfold gap rise
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one,← ez]
  field_simp
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

lemma gap_one : 0 < gap 1 := by
  unfold gap rise
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_add (by norm_num : (0:ℝ)<2)]
  norm_num

lemma gap_delta (hx : 0 < x) : delta (1+x) (1+2*x) = -(x * (1+x) * (2:ℝ)^(1+x)) * gap x := by
  unfold delta gap rise
  rw [show (1:ℝ)+2*x = (1+x)+x by ring,
    Real.rpow_add (by norm_num : (0:ℝ)<2) (1+x) x,
    Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  have h := add_pos one_pos hx
  field_simp
  ring

def disc (p : ℝ) := delta (1+p/2) (1+p)

theorem threshold :
    ∃ c : ℝ, 1 < c ∧ c < 2 ∧ ∀ p : ℝ, 0 < p →
      (0 < disc p ↔ p < c) ∧ (disc p = 0 ↔ p = c) ∧ (disc p < 0 ↔ c < p) := by
  have cont := gap_cont.mono (show Icc ((1:ℝ)/2) 1 ⊆ Ioi 0 from
    fun _ h => lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) h.1)
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc (by norm_num : (1:ℝ)/2 ≤ 1) cont
    (show (0:ℝ) ∈ Icc (gap (1/2)) (gap 1) from ⟨gap_half.le,gap_one.le⟩)
  have hl : 1/2 < t := lt_of_le_of_ne ht.1 (by intro e; subst t; linarith [gap_half])
  have hu : t < 1 := lt_of_le_of_ne ht.2 (by intro e; subst t; linarith [gap_one])
  refine ⟨2*t,by linarith,by linarith,?_⟩
  intro p hp
  have hx : 0 < p/2 := by linarith
  have he : disc p = -(p/2 * (1+p/2) * (2:ℝ)^(1+p/2)) * gap (p/2) := by
    simpa only [show 2*(p/2)=p by ring,disc] using gap_delta hx
  have hn : -(p/2 * (1+p/2) * (2:ℝ)^(1+p/2)) < 0 := by
    exact neg_neg_of_pos (by positivity)
  have htp : t ∈ Ioi (0:ℝ) := show 0 < t by linarith
  rcases lt_trichotomy (p/2) t with h|h|h
  · have hneg := (gap_mono hx htp h).trans_eq hz
    have hpos := he.symm ▸ mul_pos_of_neg_of_neg hn hneg
    constructor
    · exact iff_of_true hpos (by linarith)
    exact ⟨iff_of_false (ne_of_gt hpos) (by linarith),
      iff_of_false (not_lt.mpr hpos.le) (by linarith)⟩
  · rw [he,h,hz,mul_zero]
    simp only [lt_self_iff_false,eq_self, false_iff,true_iff]
    constructor <;> [linarith; constructor <;> linarith]
  · have hpos := hz.symm.trans_lt (gap_mono htp hx h)
    have hneg : disc p < 0 := he.trans_lt (mul_neg_of_neg_of_pos hn hpos)
    exact ⟨iff_of_false (not_lt.mpr hneg.le) (by linarith),
      iff_of_false (ne_of_lt hneg) (by linarith), iff_of_true hneg (by linarith)⟩

end Threshold

/-! ## Differentiating a single bond twice -/

section Jets
variable {B C k u v x y h : ℝ}

/-- A two-jet at zero, with actual derivatives on a neighbourhood. -/
def Jet (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t) ∧ HasDerivAt g b 0 ∧ g 0 = a

lemma Jet.actual {f : ℝ → ℝ} {a b : ℝ} (h : Jet f a b) :
    HasDerivAt f a 0 ∧ HasDerivAt (deriv f) b 0 := by
  obtain ⟨g,hg,hd,rfl⟩ := h
  refine ⟨hg.self_of_nhds, hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [hg] with t ht using ht.deriv

lemma Jet.add {f g : ℝ → ℝ} {a b c d : ℝ} (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => f t + g t) (a+c) (b+d) := by
  obtain ⟨p,hp,hpd,rfl⟩ := hf
  obtain ⟨q,hq,hqd,rfl⟩ := hg
  refine ⟨fun t => p t + q t,?_,hpd.add hqd,rfl⟩
  filter_upwards [hp,hq] with t ht hs using ht.add hs

lemma Jet.scale {f : ℝ → ℝ} {a b : ℝ} (hf : Jet f a b) (r : ℝ) :
    Jet (fun t => r * f t) (r*a) (r*b) := by
  obtain ⟨p,hp,hpd,rfl⟩ := hf
  refine ⟨fun t => r * p t,?_,hpd.const_mul r,rfl⟩
  filter_upwards [hp] with t ht using ht.const_mul r

lemma Jet.congr {f g : ℝ → ℝ} {a b : ℝ} (hf : Jet f a b) (e : g =ᶠ[𝓝 0] f) :
    Jet g a b := by
  obtain ⟨p,hp,hpd,h0⟩ := hf
  refine ⟨p,?_,hpd,h0⟩
  filter_upwards [hp, eventually_eventually_nhds.mpr e] with t ht he
  exact ht.congr_of_eventuallyEq he

def phi (B C k u : ℝ) := u^(1-C)/(C-1) - k * (u^(1-B)/(B-1))
def force (B C k u : ℝ) := k * powN B u - powN C u

lemma phi_term (hb : 1 < B) (hu : 0 < u) :
    HasDerivAt (fun t : ℝ => t^(1-B)/(B-1)) (-powN B u) u := by
  convert (Real.hasDerivAt_rpow_const (p:=1-B) (.inl hu.ne')).div_const (B-1) using 1
  rw [show 1-B-1 = -B by ring]
  unfold powN
  have := sub_pos.mpr hb
  field_simp
  ring

lemma phi_d (hb : 1 < B) (hc : B < C) (k : ℝ) (hu : 0 < u) :
    HasDerivAt (phi B C k) (force B C k u) u := by
  convert (phi_term (hb.trans hc) hu).sub ((phi_term hb hu).const_mul k) using 1
  unfold force
  ring

lemma force_d (B C k : ℝ) (hu : 0 < u) :
    HasDerivAt (force B C k) (stiff B C k u / u) u := by
  convert ((pd B hu).const_mul k).sub (pd C hu) using 1
  unfold stiff
  ring

def dist2 (x y r s t : ℝ) := (x+t*r)^2 + (y+t*s)^2
def speed (x y r s t : ℝ) := 2 * ((x+t*r)*r + (y+t*s)*s)
def pair (B C k x y r s t : ℝ) := phi B C k (dist2 x y r s t)

lemma dist_d (x y r s t : ℝ) : HasDerivAt (dist2 x y r s) (speed x y r s t) t := by
  have ha := ((hasDerivAt_id' t).mul_const r).const_add x
  have hb := ((hasDerivAt_id' t).mul_const s).const_add y
  convert (ha.pow 2).add (hb.pow 2) using 1
  unfold speed
  norm_num
  ring

lemma speed_d (x y r s : ℝ) : HasDerivAt (speed x y r s) (2*(r^2+s^2)) 0 := by
  have ha := (((hasDerivAt_id' (0:ℝ)).mul_const r).const_add x).mul_const r
  have hb := (((hasDerivAt_id' (0:ℝ)).mul_const s).const_add y).mul_const s
  convert (ha.add hb).const_mul 2 using 1

lemma pair_jet (hb : 1 < B) (hc : B < C) (k x y r s : ℝ) (hu : 0 < u) (he : x^2+y^2=u) :
    Jet (pair B C k x y r s) (2*force B C k u*(x*r+y*s))
      (2*force B C k u*(r^2+s^2) + 4*(stiff B C k u/u)*(x*r+y*s)^2) := by
  have e : dist2 x y r s 0 = u := by simp [dist2,he]
  have p : 0 < dist2 x y r s 0 := e.symm ▸ hu
  refine ⟨fun t => force B C k (dist2 x y r s t) * speed x y r s t,?_,?_,?_⟩
  · filter_upwards [(dist_d x y r s 0).continuousAt.eventually (lt_mem_nhds p)]
      with t ht
    exact (phi_d hb hc k ht).comp t (dist_d x y r s t)
  · convert ((force_d B C k p).comp 0 (dist_d x y r s 0)).mul
      (speed_d x y r s) using 1
    simp [Function.comp_def,e,speed]
    ring
  · dsimp only
    rw [e]
    unfold speed
    ring

end Jets

/-! ## The six bonds and unrestricted velocities -/

section Motion
variable {B C k u v x y h : ℝ}

abbrev Plane := ℝ × ℝ
abbrev Four := (Plane × Plane) × (Plane × Plane)

def assemble (X Y m n r s t l : ℝ) : Four :=
  (((X+r,Y+t),(X-r,Y-t)),((X-m+l,Y-n+s),(X-m-l,Y-n-s)))

/-- Sum of the six unordered bonds with a prescribed bond energy. -/
def bonds (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (a b : ℝ) (w : Four) (z : ℝ) :=
  let A := w.1.1
  let D := w.1.2
  let H := w.2.1
  let K := w.2.2
  f (2*a) 0 (A.1-D.1) (A.2-D.2) z + f 0 (2*b) (H.1-K.1) (H.2-K.2) z +
    (f a (-b) (A.1-H.1) (A.2-H.2) z + f a b (A.1-K.1) (A.2-K.2) z +
    f (-a) (-b) (D.1-H.1) (D.2-H.2) z + f (-a) b (D.1-K.1) (D.2-K.2) z)

def energy (B C k a b : ℝ) := bonds (pair B C k) a b

def sides (B C k a b m n r s t l z : ℝ) :=
  pair B C k a (-b) (m+r-l) (n+t-s) z + pair B C k a b (m+r+l) (n+t+s) z +
  pair B C k (-a) (-b) (m-r-l) (n-t-s) z + pair B C k (-a) b (m-r+l) (n-t+s) z

lemma assembled (B C k a b X Y m n r s t l : ℝ) :
    energy B C k a b (assemble X Y m n r s t l) =
    fun z => pair B C k (2*a) 0 (2*r) (2*t) z + pair B C k 0 (2*b) (2*l) (2*s) z +
      sides B C k a b m n r s t l z := by
  funext z
  unfold energy bonds assemble sides
  dsimp only
  ring_nf

lemma sides_jet (hb : 1 < B) (hc : B < C) (k a b m n r s t l : ℝ) (e : a^2+b^2=1) :
    Jet (sides B C k a b m n r s t l)
      (8*force B C k 1*(a*r+b*s))
      (8*force B C k 1*(m^2+n^2+r^2+s^2+t^2+l^2) +
       16*stiff B C k 1*((a*r+b*s)^2+(b*t+a*l)^2+a^2*m^2+b^2*n^2)) := by
  have j1 := pair_jet hb hc k a (-b) (m+r-l) (n+t-s) one_pos (by simpa using e)
  have j2 := pair_jet hb hc k a b (m+r+l) (n+t+s) one_pos e
  have j3 := pair_jet hb hc k (-a) (-b) (m-r-l) (n-t-s) one_pos (by simpa using e)
  have j4 := pair_jet hb hc k (-a) b (m-r+l) (n-t+s) one_pos (by simpa using e)
  convert ((j1.add j2).add j3).add j4 using 1 <;> ring

lemma axial_jet (hb : 1 < B) (hc : B < C) (k a b r s t l : ℝ)
    (hu : 0 < u) (hv : 0 < v) (ea : 4*a^2=u) (eb : 4*b^2=v) :
    Jet (fun z => pair B C k (2*a) 0 (2*r) (2*t) z + pair B C k 0 (2*b) (2*l) (2*s) z)
      (8*(force B C k u*a*r + force B C k v*b*s))
      (8*(force B C k u*(r^2+t^2) + force B C k v*(l^2+s^2)) +
       16*(stiff B C k u*r^2 + stiff B C k v*s^2)) := by
  have j1 := pair_jet hb hc k (2*a) 0 (2*r) (2*t) hu (by linarith)
  have j2 := pair_jet hb hc k 0 (2*b) (2*l) (2*s) hv (by linarith)
  convert j1.add j2 using 1
  · ring
  · have e1 : 4*(stiff B C k u/u)*(2*a*(2*r)+0*(2*t))^2 = 16*stiff B C k u*r^2 := by
      field_simp
      rw [← ea]
      ring
    have e2 : 4*(stiff B C k v/v)*(0*(2*l)+2*b*(2*s))^2 = 16*stiff B C k v*s^2 := by
      field_simp
      rw [← eb]
      ring
    rw [e1,e2]
    ring

end Motion

/-! ## Criticality in eight coordinates -/

section Frame
variable {B C k u v x y h : ℝ}

variable {a b : ℝ}

/-- Unit side length, with the shorter diagonal first. -/
structure Frame (a b u : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hu : 0 < u
  ht : u ≤ 2
  ea : 4*a^2 = u
  eb : 4*b^2 = 4-u
  unit : a^2+b^2 = 1

lemma Frame.other (f : Frame a b u) : 0 < 4-u := by linarith [f.ht]

lemma make_frame (hu : 0 < u) (ht : u ≤ 2) :
    Frame (Real.sqrt (u/4)) (Real.sqrt ((4-u)/4)) u := by
  have hv : 0 < 4-u := by linarith
  have h1 := Real.sq_sqrt (show 0 ≤ u/4 by positivity)
  have h2 := Real.sq_sqrt (show 0 ≤ (4-u)/4 by positivity)
  exact ⟨by positivity,by positivity,hu,ht,by linarith,by linarith,by linarith⟩

def firstForm (B C k a b u r s : ℝ) :=
  8*((force B C k 1 + force B C k u)*a*r + (force B C k 1 + force B C k (4-u))*b*s)
def secondForm (B C k a b u m n r s t l : ℝ) :=
  8*((force B C k 1 + force B C k u)*(r^2+t^2) +
    (force B C k 1 + force B C k (4-u))*(l^2+s^2) + force B C k 1*(m^2+n^2)) +
  16*(stiff B C k u*r^2 + stiff B C k (4-u)*s^2 +
    stiff B C k 1*((a*r+b*s)^2+(b*t+a*l)^2+a^2*m^2+b^2*n^2))

lemma all_jet (hb : 1 < B) (hc : B < C) (f : Frame a b u)
    (k X Y m n r s t l : ℝ) :
    Jet (energy B C k a b (assemble X Y m n r s t l))
      (firstForm B C k a b u r s) (secondForm B C k a b u m n r s t l) := by
  rw [assembled]
  have j1 := axial_jet hb hc k a b r s t l f.hu f.other f.ea f.eb
  have j2 := sides_jet hb hc k a b m n r s t l f.unit
  unfold firstForm secondForm
  convert j1.add j2 using 1 <;> ring

lemma force_one (B C k : ℝ) : force B C k 1 = k-1 := by simp [force,powN]
lemma stiff_one (B C k : ℝ) : stiff B C k 1 = C-B*k := by simp [stiff,powN]

lemma force_zero (hu : 0 < u) :
    force B C k 1 + force B C k u = 0 ↔ k = ratio B C u := by
  rw [force_one,ratio_iff hu]
  unfold force
  constructor <;> intro he <;> linarith

lemma assemble_onto (w : Four) : ∃ X Y m n r s t l : ℝ, assemble X Y m n r s t l = w := by
  rcases w with ⟨⟨⟨i,j⟩,⟨p,q⟩⟩,⟨⟨c,d⟩,⟨e,g⟩⟩⟩
  refine ⟨(i+p)/2,(j+q)/2,(i+p-c-e)/2,(j+q-d-g)/2,(i-p)/2,(d-g)/2,(j-q)/2,(c-e)/2,?_⟩
  simp only [assemble,Prod.mk.injEq]
  constructor <;> constructor <;> constructor <;> ring

def Stationary (E : Four → ℝ → ℝ) := ∀ w, HasDerivAt (E w) 0 0

theorem stationary_iff (hb : 1 < B) (hc : B < C) (f : Frame a b u) :
    Stationary (energy B C k a b) ↔ balanced B C k u := by
  unfold balanced
  rw [← force_zero f.hu, ← force_zero f.other]
  constructor
  · intro eq
    have ex := ((all_jet hb hc f k 0 0 0 0 1 0 0 0).actual.1).unique (eq _)
    have ey := ((all_jet hb hc f k 0 0 0 0 0 1 0 0).actual.1).unique (eq _)
    simp [firstForm, f.ha.ne', f.hb.ne'] at ex ey
    exact ⟨ex,ey⟩
  · rintro ⟨hx,hy⟩ w
    obtain ⟨X,Y,m,n,r,s,t,l,rfl⟩ := assemble_onto w
    simpa [firstForm,hx,hy] using (all_jet hb hc f k X Y m n r s t l).actual.1

end Frame

/-! ## Signs of the Hessian blocks -/

section Blocks
variable {B C k u v x y h : ℝ}

variable {a b T U V : ℝ}

def rad (a b T U V : ℝ) := T + a^2*U + b^2*V
def mix (a b U V : ℝ) := a*b*(V-U)
def det2 (a b T U V : ℝ) := a^2*V*(T+U) + b^2*U*(T+V)
def center (k a T : ℝ) := T*a^2 + (k-1)/2

lemma stiff_sum (hu : 0 < u) (he : k = ratio B C u) :
    stiff B C k 1 + stiff B C k u = (C-B)*k*(1+powN B u) := by
  rw [stiff_one]
  unfold stiff
  linear_combination -C * ((ratio_iff hu).mp he)

lemma stiff_pos (hb : 0 < B) (hc : B < C) (hk : k < 1) : 0 < stiff B C k 1 := by
  rw [stiff_one]
  nlinarith only [hc,mul_pos hb (sub_pos.mpr hk)]

lemma small_force (hc : B < C) (hu : 1 < u) (hk : k < 1) (he : k = ratio B C u) :
    1-k ≤ (C-B)*(u-1) := by
  have hp : 0 < u := by linarith
  have hw := (ratio_iff hp).mp he
  have pw := pp B hp
  have heq : powN C u = powN B u * u^(B-C) := by
    unfold powN
    rw [← Real.rpow_add hp]
    ring_nf
  rw [heq] at hw
  have h1 : 1-k ≤ 1 - u^(B-C) := by
    apply sub_le_sub_left
    apply le_of_mul_le_mul_left _ pw
    linarith only [hw,hk]
  refine h1.trans ?_
  rw [Real.rpow_def_of_pos hp]
  linarith only [Real.add_one_le_exp (Real.log u * (B-C)),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) (sub_nonneg.mpr hc.le)]

lemma center_pos (hb : 0 < B) (hc : B < C) (f : Frame a b u) (he : balanced B C k u) :
    0 < center k a (stiff B C k 1) ∧ 0 < center k b (stiff B C k 1) := by
  obtain ⟨hu,_,hk⟩ := inside hc f.hu f.ht he
  have h := small_force hc hu hk he.1
  have ht : C-B < stiff B C k 1 := by
    rw [stiff_one]
    nlinarith only [mul_pos hb (sub_pos.mpr hk)]
  have ha : (1-k)/2 < stiff B C k 1*a^2 := by
    have aux : (1-k)/2 ≤ (C-B)*a^2 := by
      linarith only [h,mul_le_mul_of_nonneg_left
        (show u-1 ≤ 2*a^2 by linarith [f.ea,f.ht]) (sub_nonneg.mpr hc.le)]
    exact aux.trans_lt (mul_lt_mul_of_pos_right ht (pow_pos f.ha 2))
  have hb' := mul_le_mul_of_nonneg_left (show a^2 ≤ b^2 by linarith [f.ea,f.eb,f.ht])
    (stiff_pos hb hc hk).le
  unfold center
  constructor <;> linarith only [ha,hb']

lemma rad_pos (hc : B < C) (f : Frame a b u) (he : balanced B C k u) :
    0 < rad a b (stiff B C k 1) (stiff B C k u) (stiff B C k (4-u)) := by
  have hk := (inside hc f.hu f.ht he).2.1
  have hx := mul_pos (pow_pos f.ha 2) (mul_pos (mul_pos (sub_pos.mpr hc) hk)
    (add_pos one_pos (pp B f.hu)))
  have hy := mul_pos (pow_pos f.hb 2) (mul_pos (mul_pos (sub_pos.mpr hc) hk)
    (add_pos one_pos (pp B f.other)))
  rw [← stiff_sum f.hu he.1] at hx
  rw [← stiff_sum f.other he.2] at hy
  unfold rad
  linarith only [hx,hy,congrArg (fun z => z * stiff B C k 1) f.unit]

lemma det_pos (hb : 0 < B) (hc : B < C) (f : Frame a b u) (ht : u < 2)
    (he : balanced B C k u) :
    0 < det2 a b (stiff B C k 1) (stiff B C k u) (stiff B C k (4-u)) := by
  obtain ⟨hu,hk,_⟩ := inside hc f.hu f.ht he
  have eq := ((off_iff hb f.hu ht).mp he).2.trans (cut_lt B C ht)
  have h := test_pos hb hc hu.le (by linarith : u < 4-u) eq
  have p := mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hc) hk) f.hu) f.other) h
  unfold det2
  rw [stiff_sum f.hu he.1, stiff_sum f.other he.2]
  have e : a^2 = u/4 := by linarith [f.ea]
  have g : b^2 = (4-u)/4 := by linarith [f.eb]
  rw [e,g]
  refine (div_pos p (by norm_num : (0:ℝ)<4)).trans_eq ?_
  unfold test
  have := f.hu
  have := f.other
  field_simp [f.hu.ne', f.other.ne']
  ring

def indicator (B C u : ℝ) := if u = 2 then delta B C else 1

lemma square_stiff (hb : 0 < B) (he : k = ratio B C 2) :
    ∃ c : ℝ, 0 < c ∧ stiff B C k 2 = c * delta B C := by
  have p : (0:ℝ) < 2 := by norm_num
  have pu := pp B p
  have pv := add_pos one_pos pu
  refine ⟨B * powN B 2 / ((1+powN B 2) * (B * (2:ℝ)^C)),by positivity,?_⟩
  rw [stiff_eq C k hb p]
  have h : (grad B C 2 - k) * (1+powN B 2) = delta B C / (B * (2:ℝ)^C) := by
    rw [← level_two hb C]
    unfold level
    rw [show (4:ℝ)-2=2 by norm_num, show cut B C 2 = grad B C 2 by simp [cut]]
    linarith only [(ratio_iff p).mp he]
  rw [show grad B C 2 - k = _ from (eq_div_iff pv.ne').mpr h]
  field_simp
  ring

theorem det_sign (hb : 0 < B) (hc : B < C) (f : Frame a b u)
    (he : balanced B C k u) :
    ∃ c : ℝ, 0 < c ∧
      det2 a b (stiff B C k 1) (stiff B C k u) (stiff B C k (4-u)) =
        c * indicator B C u := by
  rcases f.ht.eq_or_lt with e | e
  · subst u
    obtain ⟨c,hc0,eq⟩ := square_stiff hb he.1
    have hk := (inside hc f.hu f.ht he).2.1
    have hpos : 0 < stiff B C k 1 + stiff B C k 2 := by
      rw [stiff_sum f.hu he.1]
      exact mul_pos (mul_pos (sub_pos.mpr hc) hk) (add_pos one_pos (pp B f.hu))
    refine ⟨c*(stiff B C k 1 + stiff B C k 2),mul_pos hc0 hpos,?_⟩
    rw [show (4:ℝ)-2=2 by norm_num]
    simp only [indicator,if_true,det2,eq]
    linear_combination (c * delta B C * (stiff B C k 1 + c * delta B C)) * f.unit
  · exact ⟨_,det_pos hb hc f e he,by simp [indicator,e.ne]⟩

end Blocks

/-! ## An explicit linear equivalence with the rigid directions first -/

section Basis
variable {B C k u v x y h : ℝ}

variable {a b : ℝ}

def layout (w : Four) : Four :=
  assemble w.1.1.1 w.1.1.2 w.2.1.1 w.2.1.2 w.2.2.1 w.2.2.2 w.1.2.1 w.1.2.2

def unlayout (w : Four) : Four :=
  let i := w.1.1.1
  let j := w.1.1.2
  let p := w.1.2.1
  let q := w.1.2.2
  let c := w.2.1.1
  let d := w.2.1.2
  let e := w.2.2.1
  let g := w.2.2.2
  ((((i+p)/2,(j+q)/2),((j-q)/2,(c-e)/2)),
    (((i+p-c-e)/2,(j+q-d-g)/2),((i-p)/2,(d-g)/2)))

def layoutEquiv : Four ≃ₗ[ℝ] Four where
  toFun := layout
  invFun := unlayout
  left_inv := by
    rintro ⟨⟨⟨i,j⟩,⟨p,q⟩⟩,⟨⟨c,d⟩,⟨e,g⟩⟩⟩
    simp only [layout,unlayout,assemble,Prod.mk.injEq]
    constructor <;> constructor <;> constructor <;> ring
  right_inv := by
    rintro ⟨⟨⟨i,j⟩,⟨p,q⟩⟩,⟨⟨c,d⟩,⟨e,g⟩⟩⟩
    simp only [layout,unlayout,assemble,Prod.mk.injEq]
    constructor <;> constructor <;> constructor <;> ring
  map_add' := by
    intro w z
    ext <;> simp [layout,assemble] <;> ring
  map_smul' := by
    intro c w
    ext <;> simp [layout,assemble] <;> ring

def tilt (a b q : ℝ) (w : Four) : Four :=
  let O := w.1.2.1
  let H := w.1.2.2
  let Z := w.2.2.1
  let D := w.2.2.2
  ((w.1.1,(a*O+b*H, -b*O+a*H)),(w.2.1,(a*(Z-q*D)-b*D,b*(Z-q*D)+a*D)))

def untilt (a b q : ℝ) (w : Four) : Four :=
  let t := w.1.2.1
  let l := w.1.2.2
  let r := w.2.2.1
  let s := w.2.2.2
  ((w.1.1,(a*t-b*l,b*t+a*l)),(w.2.1,(a*r+b*s+q*(-b*r+a*s),-b*r+a*s)))

def tiltEquiv (e : a^2+b^2=1) (q : ℝ) : Four ≃ₗ[ℝ] Four where
  toFun := tilt a b q
  invFun := untilt a b q
  left_inv := by
    rintro ⟨⟨⟨i,j⟩,⟨O,H⟩⟩,⟨⟨m,n⟩,⟨Z,D⟩⟩⟩
    simp only [tilt,untilt,Prod.mk.injEq,true_and]
    exact ⟨⟨by linear_combination O*e,by linear_combination H*e⟩,
      ⟨by linear_combination Z*e,by linear_combination D*e⟩⟩
  right_inv := by
    rintro ⟨⟨⟨i,j⟩,⟨t,l⟩⟩,⟨⟨m,n⟩,⟨r,s⟩⟩⟩
    simp only [tilt,untilt,Prod.mk.injEq,true_and]
    exact ⟨⟨by linear_combination t*e,by linear_combination l*e⟩,
      ⟨by linear_combination r*e,by linear_combination s*e⟩⟩
  map_add' := by
    intro w z
    ext <;> simp [tilt] <;> ring
  map_smul' := by
    intro c w
    ext <;> simp [tilt] <;> ring

def change (e : a^2+b^2=1) (q : ℝ) := (tiltEquiv e q).trans layoutEquiv

def rigid (a b X Y O : ℝ) : Four :=
  (((X,Y+a*O),(X,Y-a*O)),((X-b*O,Y),(X+b*O,Y)))

lemma change_rigid (e : a^2+b^2=1) (q X Y O : ℝ) :
    change e q (((X,Y),(O,0)),((0,0),(0,0))) = rigid a b X Y O := by
  change layout (tilt a b q _) = _
  simp [layout,tilt,assemble,rigid]
  ring_nf

end Basis

/-! ## Completing the square in the axial block -/

section Congruence
variable {B C k u v x y h : ℝ}

variable {a b T U V : ℝ}

lemma normal_rad (e : a^2+b^2=1) (hA : 0 < rad a b T U V) (z d : ℝ) :
    let q := mix a b U V / rad a b T U V
    let r := a*(z-q*d)-b*d
    let s := b*(z-q*d)+a*d
    T*(a*r+b*s)^2 + U*r^2 + V*s^2 =
      rad a b T U V*z^2 + det2 a b T U V/rad a b T U V*d^2 := by
  have hdet : rad a b T U V*(b^2*U + a^2*V) - mix a b U V ^ 2 =
      det2 a b T U V := by
    unfold rad mix det2
    linear_combination (a^2+b^2) * U * V * e
  have aux : ∀ Z : ℝ,
      T*(a*(a*Z-b*d)+b*(b*Z+a*d))^2 + U*(a*Z-b*d)^2 + V*(b*Z+a*d)^2 =
      rad a b T U V*Z^2 + 2*mix a b U V*Z*d + (b^2*U + a^2*V)*d^2 := by
    intro Z
    rw [show a*(a*Z-b*d)+b*(b*Z+a*d) = Z by linear_combination Z*e]
    unfold rad mix
    ring
  dsimp only
  rw [aux,← hdet]
  field_simp
  ring

def diagonal (H M N A D : ℝ) (w : Four) :=
  H*w.1.2.2^2 + M*w.2.1.1^2 + N*w.2.1.2^2 + A*w.2.2.1^2 + D*w.2.2.2^2

lemma second_eq (f : Frame a b u) (he : balanced B C k u) (m n r s t l : ℝ) :
    let T := stiff B C k 1
    secondForm B C k a b u m n r s t l =
      16*(T*(b*t+a*l)^2 + center k a T*m^2 + center k b T*n^2 +
        (T*(a*r+b*s)^2 + stiff B C k u*r^2 + stiff B C k (4-u)*s^2)) := by
  dsimp only [secondForm,center]
  rw [(force_zero f.hu).mpr he.1,(force_zero f.other).mpr he.2,force_one]
  ring

lemma normal_jet (hb : 1 < B) (hc : B < C) (f : Frame a b u) (he : balanced B C k u)
    (w : Four) :
    let T := stiff B C k 1
    let U := stiff B C k u
    let V := stiff B C k (4-u)
    let A := rad a b T U V
    let L := change f.unit (mix a b U V/A)
    Jet (energy B C k a b (L w)) 0
      (16 * diagonal T (center k a T) (center k b T) A (det2 a b T U V/A) w) := by
  intro T U V A L
  rcases w with ⟨⟨⟨X,Y⟩,⟨O,H⟩⟩,⟨⟨m,n⟩,⟨Z,D⟩⟩⟩
  let q := mix a b U V/A
  have h := all_jet hb hc f k X Y m n (a*(Z-q*D)-b*D) (b*(Z-q*D)+a*D) (a*O+b*H) (-b*O+a*H)
  convert h using 1
  · simp only [firstForm,(force_zero f.hu).mpr he.1,(force_zero f.other).mpr he.2]
    ring
  · rw [second_eq f he,show b*(a*O+b*H)+a*(-b*O+a*H)=H by linear_combination H*f.unit]
    have hn := normal_rad f.unit (rad_pos hc f he) Z D
    dsimp only at hn
    dsimp only [diagonal,q,A,T,U,V]
    rw [hn]
    ring

end Congruence

/-! ## Return to the physical potential and length scale -/

section Physical
variable {B C k u v x y h : ℝ}

variable {a b c ρ P Q : ℝ}

def bond (P Q c ρ x y r s t : ℝ) :=
  (ρ * Real.sqrt (dist2 x y r s t)) ^ (-P) -
    c * (ρ * Real.sqrt (dist2 x y r s t)) ^ (-Q)

def physical (P Q c ρ a b : ℝ) := bonds (bond P Q c ρ) a b

def factor (C ρ : ℝ) := (C-1)*ρ^(-(2*(C-1)))
def param (B C c ρ : ℝ) := c*(B-1)/(C-1) * ρ^(2*(C-B))
def side (B C c k : ℝ) := (k/(c*(B-1)/(C-1)))^((2*(C-B))⁻¹)

lemma scale_pos (hc : 1 < C) (hr : 0 < ρ) : 0 < factor C ρ :=
  mul_pos (sub_pos.mpr hc) (Real.rpow_pos_of_pos hr _)

lemma side_pos (hb : 1 < B) (hc : B < C) (hc' : 0 < c) (hk : 0 < k) :
    0 < side B C c k := by
  have h1 := sub_pos.mpr hb
  have h2 := sub_pos.mpr (hb.trans hc)
  unfold side
  positivity

lemma param_iff (hb : 1 < B) (hc : B < C) (hc' : 0 < c) (hr : 0 < ρ) (hk : 0 < k) :
    param B C c ρ = k ↔ ρ = side B C c k := by
  have h1 := sub_pos.mpr hb
  have h2 := sub_pos.mpr (hb.trans hc)
  have h3 : 0 < 2*(C-B) := by linarith
  have h4 : 0 < c*(B-1)/(C-1) := by positivity
  unfold param side
  rw [mul_comm,← eq_div_iff h4.ne']
  constructor
  · intro he
    rw [← he, Real.rpow_rpow_inv hr.le h3.ne']
  · intro he
    rw [he,Real.rpow_inv_rpow (by positivity) h3.ne']

lemma split_power (hr : 0 < ρ) (hy : 0 ≤ y) (C : ℝ) :
    (ρ*Real.sqrt y)^(-(2*(C-1))) = ρ^(-(2*(C-1))) * y^(1-C) := by
  rw [Real.mul_rpow hr.le (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,← Real.rpow_mul hy]
  ring_nf

lemma bond_scale (hb : 1 < B) (hc : B < C) (hr : 0 < ρ) (c x y r s t : ℝ) :
    bond (2*(C-1)) (2*(B-1)) c ρ x y r s t =
      factor C ρ * pair B C (param B C c ρ) x y r s t := by
  have hy : 0 ≤ dist2 x y r s t := by unfold dist2; positivity
  have e : ρ^(-(2*(B-1))) = ρ^(-(2*(C-1))) * ρ^(2*(C-B)) := by
    rw [← Real.rpow_add hr]
    ring_nf
  have h1 := sub_pos.mpr hb
  have h2 := sub_pos.mpr (hb.trans hc)
  unfold bond factor pair param phi
  rw [split_power hr hy,split_power hr hy,e]
  field_simp
  ring

theorem physical_scale (hb : 1 < B) (hc : B < C) (hr : 0 < ρ) (c a b : ℝ) (w : Four) :
    physical (2*(C-1)) (2*(B-1)) c ρ a b w =
      fun t => factor C ρ * energy B C (param B C c ρ) a b w t := by
  funext t
  simp only [physical,bonds,energy,bond_scale hb hc hr,mul_add]

lemma factor_iff {E : Four → ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    Stationary (fun w t => r * E w t) ↔ Stationary E := by
  constructor
  · intro h w
    have e := (h w).const_mul r⁻¹
    simpa [← mul_assoc,hr.ne'] using e
  · intro h w
    simpa using (h w).const_mul r

theorem physical_iff (hb : 1 < B) (hc : B < C) (hr : 0 < ρ) (f : Frame a b u) (c : ℝ) :
    Stationary (physical (2*(C-1)) (2*(B-1)) c ρ a b) ↔
      balanced B C (param B C c ρ) u := by
  rw [funext (physical_scale hb hc hr c a b),factor_iff (scale_pos (hb.trans hc) hr),
    stationary_iff hb hc f]

end Physical

/-! ## Classification and directional certificates -/

section Inertia
variable {B C k u v x y h : ℝ}

variable {a b c ρ P Q : ℝ}

/-- A congruence certificate for the Hessian. The first three coordinates
are literal infinitesimal rigid motions. The other five are diagonal, with
four positive entries and the last one a positive multiple of σ. -/
def Normal (E : Four → ℝ → ℝ) (a b σ : ℝ) : Prop :=
  ∃ L : Four ≃ₗ[ℝ] Four,
    (∀ X Y O, L (((X,Y),(O,0)),((0,0),(0,0))) = rigid a b X Y O) ∧
    ∃ H M N A D : ℝ, 0 < H ∧ 0 < M ∧ 0 < N ∧ 0 < A ∧ 0 < D ∧
      ∀ w : Four, HasDerivAt (E (L w)) 0 0 ∧
        HasDerivAt (deriv (E (L w))) (diagonal H M N A (D*σ) w) 0

lemma diagonal_scale (r H M N A D σ : ℝ) (w : Four) :
    diagonal (r*H) (r*M) (r*N) (r*A) (r*D*σ) w =
      r * diagonal H M N A (D*σ) w := by
  unfold diagonal
  ring

theorem full_normal (hb : 1 < B) (hc : B < C) (hr : 0 < ρ) (f : Frame a b u)
    (he : Stationary (physical (2*(C-1)) (2*(B-1)) c ρ a b)) :
    Normal (physical (2*(C-1)) (2*(B-1)) c ρ a b) a b (indicator B C u) := by
  let k := param B C c ρ
  have heq : balanced B C k u := (physical_iff hb hc hr f c).mp he
  let T := stiff B C k 1
  let U := stiff B C k u
  let V := stiff B C k (4-u)
  let A := rad a b T U V
  let R := factor C ρ * 16
  have hp : 0 < R := mul_pos (scale_pos (hb.trans hc) hr) (by norm_num)
  have hb0 := one_pos.trans hb
  have ht : 0 < T := stiff_pos hb0 hc (inside hc f.hu f.ht heq).2.2
  have hA : 0 < A := rad_pos hc f heq
  have hm := center_pos hb0 hc f heq
  obtain ⟨d,hd,ed⟩ := det_sign hb0 hc f heq
  refine ⟨change f.unit (mix a b U V/A),change_rigid _ _,
    R*T,R*center k a T,R*center k b T,R*A,R*(d/A),
    mul_pos hp ht,mul_pos hp hm.1,mul_pos hp hm.2,mul_pos hp hA,
    mul_pos hp (div_pos hd hA),?_⟩
  intro w
  rw [physical_scale hb hc hr,diagonal_scale]
  have h := ((normal_jet hb hc f heq w).scale (factor C ρ)).actual
  rw [mul_zero,ed,show d * indicator B C u / rad a b (stiff B C k 1)
      (stiff B C k u) (stiff B C k (4-u)) = d/A * indicator B C u by
        change d * indicator B C u / A = _
        ring,← mul_assoc] at h
  exact h

/-- The two exponents are independent and the attractive coefficient is positive. -/
def family (B C c ρ a b : ℝ) := physical (2*(C-1)) (2*(B-1)) c ρ a b

/-- At fixed u the side is unique, and every admissible u has a frame. -/
def Shape (B C u : ℝ) := u = 2 ∨ ProperRoot B C u

theorem shape_iff (hb : 1 < B) (hc : B < C) (hc' : 0 < c)
    (hr : 0 < ρ) (f : Frame a b u) :
    Stationary (family B C c ρ a b) ↔
      Shape B C u ∧ ρ = side B C c (ratio B C u) := by
  unfold family
  rw [physical_iff hb hc hr f c,← param_iff hb hc hc' hr (ratio_pos B C f.hu)]
  constructor
  · intro he
    refine ⟨?_, he.1⟩
    rcases f.ht.eq_or_lt with h|h
    · exact Or.inl h
    exact Or.inr ⟨⟨f.hu,h⟩,_,he⟩
  rintro ⟨h,e⟩
  rcases h with h | ⟨_,k,hk⟩
  · subst u
    exact square_iff.mpr e
  rw [e,← hk.1]
  exact hk

theorem realize (hb : 1 < B) (hc : B < C) (hc' : 0 < c) (hs : Shape B C u) :
    ∃ a b ρ : ℝ, Frame a b u ∧ 0 < ρ ∧ Stationary (family B C c ρ a b) := by
  have hu : 0 < u ∧ u ≤ 2 := by
    rcases hs with rfl|h
    · norm_num
    exact ⟨h.1.1,h.1.2.le⟩
  have f := make_frame hu.1 hu.2
  have h := side_pos hb hc hc' (ratio_pos B C hu.1)
  exact ⟨_,_,_,f,h,(shape_iff hb hc hc' h f).mpr ⟨hs,rfl⟩⟩

/-- Classification stated using a congruence certificate for each stationary frame. -/
def Classification (E : ℝ → ℝ → ℝ → Four → ℝ → ℝ) (B C c : ℝ) : Prop :=
  ((∃ u, ProperRoot B C u) ↔ delta B C < 0) ∧
  (∀ u v, ProperRoot B C u → ProperRoot B C v → u = v) ∧
  (∀ u, ProperRoot B C u → 1 < u ∧ u < 2 ∧ level B C u = 0) ∧
  (∀ u, u ∈ Ioo (1:ℝ) 2 → level B C u = 0 → ProperRoot B C u) ∧
  (∀ u, Shape B C u → ∃ a b ρ, Frame a b u ∧ 0 < ρ ∧ Stationary (E ρ a b)) ∧
  (∀ a b ρ u, Frame a b u → 0 < ρ →
    (Stationary (E ρ a b) ↔ Shape B C u ∧ ρ = side B C c (ratio B C u)) ∧
    (Stationary (E ρ a b) → Normal (E ρ a b) a b (indicator B C u)))

theorem classify (hb : 1 < B) (hc : B < C) (hc' : 0 < c) :
    Classification (family B C c) B C c := by
  have hb0 := one_pos.trans hb
  refine ⟨existence hb0 hc,fun _ _ => unique_root hb0 hc,?_,?_,
    fun _ h => realize hb hc hc' h,fun _ _ _ _ f hr =>
      ⟨shape_iff hb hc hc' hr f,full_normal hb hc hr f⟩⟩
  · rintro u ⟨⟨hu,ht⟩,k,he⟩
    exact ⟨(inside hc hu ht.le he).1,ht,((off_iff hb0 hu ht).mp he).1⟩
  · rintro u ⟨hu,ht⟩ h
    have hp := one_pos.trans hu
    exact ⟨⟨hp,ht⟩,cut B C u,(off_iff hb0 hp ht).mpr ⟨h,rfl⟩⟩

theorem general_mie (hq : 0 < Q) (hp : Q < P) (hc : 0 < c) :
    Classification (physical P Q c) (1+Q/2) (1+P/2) c := by
  have h := classify (show 1 < 1+Q/2 by linarith) (show 1+Q/2 < 1+P/2 by linarith) hc
  have eq : family (1+Q/2) (1+P/2) c = physical P Q c := by
    funext ρ a b
    unfold family
    rw [show 2*(1+P/2-1) = P by ring,show 2*(1+Q/2-1) = Q by ring]
  rw [eq] at h
  exact h

theorem original :
    (∀ p : ℝ, 0 < p → Classification (physical (2*p) p 2) (1+p/2) (1+p) 2) ∧
    ∃ c : ℝ, 1 < c ∧ c < 2 ∧ ∀ p : ℝ, 0 < p →
      (0 < disc p ↔ p < c) ∧ (disc p = 0 ↔ p = c) ∧ (disc p < 0 ↔ c < p) := by
  refine ⟨?_,threshold⟩
  intro p hp
  simpa only [show 2*p/2=p by ring] using
    general_mie hp (show p < 2*p by linarith) (show (0:ℝ)<2 by norm_num)

end Inertia

/-! ## Smoothness on displacement space -/

section Smooth
variable {B C k u v x y h : ℝ}

variable {a b c ρ P Q : ℝ}

/-- The energy as a function of the eight displacements, measured in side lengths. -/
def landscape (P Q c ρ a b : ℝ) (w : Four) := physical P Q c ρ a b w 1

lemma along (P Q c ρ a b : ℝ) (w : Four) :
    (fun t : ℝ => landscape P Q c ρ a b (t • w)) = physical P Q c ρ a b w := by
  funext t
  simp [landscape,physical,bonds,bond,dist2,mul_sub,mul_add,mul_assoc]

lemma bond_smooth (P Q c : ℝ) (hr : 0 < ρ) {r s : Four → ℝ} (hxy : 0 < x^2+y^2)
    (hr0 : r 0 = 0) (hs0 : s 0 = 0) (hr' : ContDiffAt ℝ 2 r 0) (hs' : ContDiffAt ℝ 2 s 0) :
    ContDiffAt ℝ 2 (fun w : Four => bond P Q c ρ x y (r w) (s w) 1) 0 := by
  have hdist : ContDiffAt ℝ 2 (fun w : Four => dist2 x y (r w) (s w) 1) 0 := by
    unfold dist2
    simp only [one_mul]
    exact ((contDiffAt_const.add hr').pow 2).add ((contDiffAt_const.add hs').pow 2)
  have hp : 0 < dist2 x y (r 0) (s 0) 1 := by simpa [dist2,hr0,hs0] using hxy
  have hroot : ContDiffAt ℝ 2 (fun w => Real.sqrt (dist2 x y (r w) (s w) 1)) 0 := by
    simp_rw [Real.sqrt_eq_rpow]
    exact hdist.rpow contDiffAt_const hp.ne'
  have hlen := (contDiffAt_const (c := ρ)).mul hroot
  have hl := mul_pos hr (Real.sqrt_pos.2 hp)
  exact (hlen.rpow contDiffAt_const hl.ne').sub
    (contDiffAt_const.mul (hlen.rpow contDiffAt_const hl.ne'))

theorem smooth (P Q c : ℝ) (hr : 0 < ρ) (f : Frame a b u) :
    ContDiffAt ℝ 2 (landscape P Q c ρ a b) 0 := by
  have h1 : 0 < (2*a)^2 + (0:ℝ)^2 := by nlinarith [f.ha]
  have h2 : 0 < (0:ℝ)^2 + (2*b)^2 := by nlinarith [f.hb]
  have h3 : 0 < a^2+b^2 := by linarith [f.unit]
  have h4 : 0 < a^2+(-b)^2 := by simpa using h3
  have h5 : 0 < (-a)^2+b^2 := by simpa using h3
  have h6 : 0 < (-a)^2+(-b)^2 := by simpa using h3
  unfold landscape physical bonds
  dsimp only
  refine ContDiffAt.add (ContDiffAt.add ?_ ?_) (ContDiffAt.add (ContDiffAt.add
    (ContDiffAt.add ?_ ?_) ?_) ?_)
  all_goals
    apply bond_smooth P Q c hr
    · assumption
    · simp
    · simp
    · apply ContDiffAt.sub <;> repeat first | apply ContDiffAt.fst | apply ContDiffAt.snd | exact contDiffAt_id
    · apply ContDiffAt.sub <;> repeat first | apply ContDiffAt.fst | apply ContDiffAt.snd | exact contDiffAt_id

end Smooth

/-! ## The second Frechet derivative -/

section Hessian
variable {B C k u v x y h : ℝ}

variable {a b c ρ P Q : ℝ}

def Hess (F : Four → ℝ) (w z : Four) := fderiv ℝ (fderiv ℝ F) 0 w z

lemma ray_d (w : Four) (x : ℝ) : HasDerivAt (fun t : ℝ => t • w) w x := by
  simpa using (hasDerivAt_id' x).smul_const w

lemma ray_first {F : Four → ℝ} (w : Four) (t : ℝ) (h : ContDiffAt ℝ 2 F (t • w)) :
    HasDerivAt (fun s : ℝ => F (s • w)) (fderiv ℝ F (t • w) w) t :=
  (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (ray_d w t)

theorem ray_second {F : Four → ℝ} (hf : ContDiffAt ℝ 2 F 0) (w : Four) :
    HasDerivAt (deriv (fun s : ℝ => F (s • w))) (Hess F w w) 0 := by
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ F) 0 := hf.fderiv_right (by norm_num)
  have h3 : DifferentiableAt ℝ (fderiv ℝ F) ((0:ℝ) • w) := by
    rw [zero_smul]
    exact h2.differentiableAt le_rfl
  have h4 := (h3.hasFDerivAt.comp_hasDerivAt 0 (ray_d w 0)).clm_apply
    (hasDerivAt_const (0:ℝ) w)
  have h5 : HasDerivAt (fun s : ℝ => fderiv ℝ F (s • w) w) (Hess F w w) 0 := by
    simpa [Function.comp_def,Hess] using h4
  apply h5.congr_of_eventuallyEq
  have h6 : Tendsto (fun s : ℝ => s • w) (𝓝 0) (𝓝 0) := by
    simpa using (ray_d w 0).continuousAt.tendsto
  filter_upwards [h6.eventually (hf.eventually (by norm_num))] with t ht
  exact (ray_first w t ht).deriv

lemma critical {F : Four → ℝ} (hf : ContDiffAt ℝ 2 F 0) :
    fderiv ℝ F 0 = 0 ↔ Stationary (fun w t => F (t • w)) := by
  have fd : ∀ w : Four, HasDerivAt (fun t : ℝ => F (t • w)) (fderiv ℝ F 0 w) 0 := by
    intro w
    simpa using ray_first w 0 (F:=F) (by simpa using hf)
  constructor
  · intro h w
    simpa [h] using fd w
  intro h
  exact ContinuousLinearMap.ext fun w => (fd w).unique (h w)

def InertiaCertificate (F : Four → ℝ) (a b σ : ℝ) : Prop :=
  ∃ L : Four ≃ₗ[ℝ] Four,
    (∀ X Y O, L (((X,Y),(O,0)),((0,0),(0,0))) = rigid a b X Y O) ∧
    ∃ H M N A D : ℝ, 0 < H ∧ 0 < M ∧ 0 < N ∧ 0 < A ∧ 0 < D ∧
      ∀ w : Four, Hess F (L w) (L w) = diagonal H M N A (D*σ) w

theorem hessian_iff (hq : 0 < Q) (hp : Q < P) (hc : 0 < c)
    (f : Frame a b u) (hr : 0 < ρ) :
    let B := 1+Q/2
    let C := 1+P/2
    let F := landscape P Q c ρ a b
    ContDiffAt ℝ 2 F 0 ∧
    (fderiv ℝ F 0 = 0 ↔ Shape B C u ∧ ρ = side B C c (ratio B C u)) ∧
    (fderiv ℝ F 0 = 0 → InertiaCertificate F a b (indicator B C u)) := by
  intro B C F
  have hs := smooth P Q c hr f
  have ch := (general_mie hq hp hc).2.2.2.2.2 a b ρ u f hr
  have he : fderiv ℝ F 0 = 0 ↔ Stationary (physical P Q c ρ a b) := by
    rw [critical hs]
    exact iff_of_eq (congrArg Stationary (funext (along P Q c ρ a b)))
  refine ⟨hs,he.trans ch.1,?_⟩
  intro h
  obtain ⟨L,hL,H,M,N,A,D,pH,pM,pN,pA,pD,e⟩ := ch.2 (he.mp h)
  refine ⟨L,hL,H,M,N,A,D,pH,pM,pN,pA,pD,?_⟩
  intro w
  have h2 := ray_second hs (L w)
  rw [along] at h2
  exact h2.unique (e w).2

end Hessian

/-! ## Coverage and specialization -/

section End
variable {B C k u v x y h : ℝ}

/-- Every ordered pair of physical half-diagonals is represented.
Interchanging the axes amounts to a rotation and relabelling. -/
theorem covers {A D : ℝ} (hA : 0 < A) (ho : A ≤ D) :
    ∃ a b u ρ : ℝ, Frame a b u ∧ 0 < ρ ∧ ρ*a = A ∧ ρ*b = D := by
  have hD := hA.trans_le ho
  let r := Real.sqrt (A^2 + D^2)
  have hr : 0 < r := by unfold r; positivity
  have er : r^2 = A^2 + D^2 := Real.sq_sqrt (by positivity)
  have h : (A/r)^2 + (D/r)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,← er,div_self (pow_ne_zero _ hr.ne')]
  have hle := pow_le_pow_left₀ (div_pos hA hr).le (div_le_div_of_nonneg_right ho hr.le) 2
  exact ⟨A/r,D/r,4*(A/r)^2,r,
    ⟨by positivity,by positivity,by positivity,by linarith,rfl,by linarith,h⟩,
    hr,by field_simp,by field_simp⟩

theorem frame_unique {a b a' b' : ℝ} (f : Frame a b u) (g : Frame a' b' u) :
    a = a' ∧ b = b' := by
  have ea : (a-a')*(a+a') = 0 := by linarith [f.ea,g.ea]
  have eb : (b-b')*(b+b') = 0 := by linarith [f.eb,g.eb]
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ea).resolve_right (add_pos f.ha g.ha).ne'),
    sub_eq_zero.mp ((mul_eq_zero.mp eb).resolve_right (add_pos f.hb g.hb).ne')⟩

/-- The original potential, with no restriction on the perturbations. -/
theorem original_hessian {p a b ρ : ℝ} (hp : 0 < p) (f : Frame a b u) (hr : 0 < ρ) :
    let F := landscape (2*p) p 2 ρ a b
    ContDiffAt ℝ 2 F 0 ∧
    (fderiv ℝ F 0 = 0 ↔ Shape (1+p/2) (1+p) u ∧
       ρ = side (1+p/2) (1+p) 2 (ratio (1+p/2) (1+p) u)) ∧
    (fderiv ℝ F 0 = 0 →
      InertiaCertificate F a b (if u = 2 then disc p else 1)) := by
  simpa only [show 2*p/2=p by ring,indicator,disc] using
    hessian_iff hp (show p < 2*p by linarith) (show (0:ℝ)<2 by norm_num) f hr

end End

/-! ## A quantitative four-mode bound -/

section Gap
variable {B C k u v x y h : ℝ}

variable {a b c ρ : ℝ}

/-- A uniform estimate using the short diagonal alone. -/
lemma compression (hb : 0 < B) (hc : B < C) (hu : 1 < u)
    (hk : k < 1) (he : k = ratio B C u) :
    2*(1-k) ≤ (C-B)*(u-1) ∧ B*(1-k) < C-B := by
  have hp : 0 < u := by linarith
  have hq := Real.rpow_pos_of_pos hp B
  have hw := (ratio_iff hp).mp he
  unfold powN at hw
  rw [Real.rpow_neg hp.le B, show -C = (B-C)-B by ring, Real.rpow_sub hp] at hw
  field_simp at hw
  have aux : (1-k)*(1+u^B) ≤ (C-B)*Real.log u := by
    rw [Real.rpow_def_of_pos hp (B-C)] at hw
    linarith only [hw,Real.add_one_le_exp (Real.log u * (B-C))]
  have he' : Real.log u * B + 1 ≤ u^B := by
    rw [Real.rpow_def_of_pos hp]
    exact Real.add_one_le_exp _
  have hl := Real.log_pos hu
  constructor
  · have h1 : 1 ≤ u^B := by linarith only [he',mul_pos hl hb]
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_pos.mpr hk).le,aux,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) (sub_pos.mpr hc).le]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+u^B by positivity)
  linarith only [mul_le_mul_of_nonneg_left aux hb.le,
    mul_le_mul_of_nonneg_left he' (sub_pos.mpr hc).le,hc]

theorem block_bounds (hb : 0 < B) (hc : B < C) (f : Frame a b u) (he : balanced B C k u) :
    let T := stiff B C k 1
    C-B < T ∧ T < 2*(C-B) ∧
    T/4 < center k a T ∧ T/4 < center k b T ∧
    T/2 < rad a b T (stiff B C k u) (stiff B C k (4-u)) := by
  intro T
  obtain ⟨hu,_,hk⟩ := inside hc f.hu f.ht he
  obtain ⟨h1,h2⟩ := compression hb hc hu hk he.1
  have ht : C-B < T := by
    unfold T
    rw [stiff_one]
    linarith only [mul_pos hb (sub_pos.mpr hk)]
  have ht' : T < 2*(C-B) := by
    unfold T
    rw [stiff_one]
    linarith only [h2]
  have hta : T/4 < center k a T := by
    unfold center
    linarith only [h1,mul_lt_mul_of_pos_right ht (sub_pos.mpr hu),
      congrArg (fun z => T*z) f.ea]
  refine ⟨ht,ht',hta,?_,?_⟩
  · have hl := mul_le_mul_of_nonneg_left (show a^2 ≤ b^2 by linarith [f.ea,f.eb,f.ht])
      (show 0 ≤ T by linarith)
    unfold center at hta ⊢
    linarith only [hta,hl]
  have hrad : ∀ y : ℝ, 0 < y → k = ratio B C y → C-B < T + stiff B C k y := by
    intro y hy ey
    unfold T
    rw [stiff_sum hy ey,mul_assoc,(ratio_iff hy).mp ey]
    linarith only [mul_pos (sub_pos.mpr hc) (pp C hy)]
  have ha := mul_lt_mul_of_pos_left (hrad u f.hu he.1) (pow_pos f.ha 2)
  have hd := mul_lt_mul_of_pos_left (hrad (4-u) f.other he.2) (pow_pos f.hb 2)
  unfold rad
  linarith only [ha,hd,ht',congrArg (fun z => z * (T-(C-B))) f.unit]

def fourModes (a b m n H Z : ℝ) : Four :=
  assemble (m/2) (n/2) m n (a*Z) (b*Z) (b*H) (a*H)

def euclideanSq (w : Four) :=
  w.1.1.1^2 + w.1.1.2^2 + w.1.2.1^2 + w.1.2.2^2 +
    w.2.1.1^2 + w.2.1.2^2 + w.2.2.1^2 + w.2.2.2^2

lemma modes_norm (e : a^2+b^2=1) (m n H Z : ℝ) :
    euclideanSq (fourModes a b m n H Z) = m^2+n^2+2*H^2+2*Z^2 := by
  dsimp only [euclideanSq,fourModes,assemble]
  linear_combination 2*(Z^2+H^2)*e

lemma modes_form (f : Frame a b u) (he : balanced B C k u) (m n H Z : ℝ) :
    let T := stiff B C k 1
    secondForm B C k a b u m n (a*Z) (b*Z) (b*H) (a*H) =
      16*(T*H^2+center k a T*m^2+center k b T*n^2+
        rad a b T (stiff B C k u) (stiff B C k (4-u))*Z^2) := by
  rw [second_eq f he]
  dsimp only [rad]
  rw [show b*(b*H)+a*(a*H)=H by linear_combination H*f.unit,
    show a*(a*Z)+b*(b*Z)=Z by linear_combination Z*f.unit]
  ring

/-- A lower bound on a four-dimensional space in the Euclidean metric.
The displacement coordinates use side length as their unit. -/
theorem four_mode_bound (hb : 1 < B) (hc : B < C) (hr : 0 < ρ) (f : Frame a b u)
    (he : Stationary (family B C c ρ a b)) (m n H Z : ℝ) :
    let w := fourModes a b m n H Z
    let F := landscape (2*(C-1)) (2*(B-1)) c ρ a b
    4*factor C ρ*stiff B C (param B C c ρ) 1*euclideanSq w ≤ Hess F w w := by
  intro w F
  let k := param B C c ρ
  have heq : balanced B C k u := (physical_iff hb hc hr f c).mp he
  have hh := ray_second (smooth (2*(C-1)) (2*(B-1)) c hr f) w
  rw [along,physical_scale hb hc hr] at hh
  have hj := ((all_jet hb hc f k (m/2) (n/2) m n (a*Z) (b*Z) (b*H) (a*H)).scale
    (factor C ρ)).actual.2
  have eq : Hess F w w = _ := hh.unique hj
  rw [eq,modes_form f heq]
  unfold w
  rw [modes_norm f.unit]
  obtain ⟨ht,_,hm,hn,hz⟩ := block_bounds (one_pos.trans hb) hc f heq
  have hp := scale_pos (hb.trans hc) hr
  have hT : 0 < stiff B C k 1 := (sub_pos.mpr hc).trans ht
  have hM := mul_le_mul_of_nonneg_right hm.le (sq_nonneg m)
  have hN := mul_le_mul_of_nonneg_right hn.le (sq_nonneg n)
  have hZ := mul_le_mul_of_nonneg_right hz.le (sq_nonneg Z)
  have hH := mul_nonneg hT.le (sq_nonneg H)
  dsimp only [k] at *
  linarith only [mul_le_mul_of_nonneg_left hM hp.le,mul_le_mul_of_nonneg_left hN hp.le,
    mul_le_mul_of_nonneg_left hZ hp.le,mul_nonneg hp.le hH]

end Gap

end Mie
end

#print axioms Mie.original
#print axioms Mie.general_mie
#print axioms Mie.hessian_iff
#print axioms Mie.original_hessian
#print axioms Mie.covers
#print axioms Mie.frame_unique
#print axioms Mie.threshold
#print axioms Mie.level_anti
#print axioms Mie.det_sign
#print axioms Mie.normal_jet
#print axioms Mie.four_mode_bound
