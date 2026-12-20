import Mathlib

open Set Filter
open scoped Topology BigOperators

namespace GammaRoot

noncomputable def g (z : ℝ) : ℝ :=
  2 * Real.log (z+1) - Real.log z - Real.log (z+2)

noncomputable def gp (z : ℝ) : ℝ :=
  2/(z+1) - 1/z - 1/(z+2)

noncomputable def gpp (z : ℝ) : ℝ :=
  1/z^2 + 1/(z+2)^2 - 2/(z+1)^2

theorem shifted_log_deriv {x : ℝ} (c : ℝ) (hc : 0 < x+c) :
    HasDerivAt (fun w : ℝ => Real.log (w+c)) (1/(x+c)) x := by
  have hh : HasDerivAt (fun w : ℝ => w+c) 1 x := (hasDerivAt_id x).add_const c
  exact hh.log hc.ne'

theorem hasDeriv_g {z : ℝ} (hz : 0 < z) : HasDerivAt g (gp z) z := by
  have h1 := (shifted_log_deriv (x:=z) 1 (by positivity)).const_mul 2
  have h0 : HasDerivAt Real.log (1/z) z := by
    simpa only [one_div] using Real.hasDerivAt_log hz.ne'
  have h2 := shifted_log_deriv (x:=z) 2 (by positivity)
  convert (h1.sub h0).sub h2 using 1
  · rfl
  · unfold gp
    ring

theorem shifted_inv_deriv {x : ℝ} (c : ℝ) (hc : 0 < x+c) :
    HasDerivAt (fun w : ℝ => 1/(w+c)) (-(1/(x+c)^2)) x := by
  have hh : HasDerivAt (fun w : ℝ => w+c) 1 x := (hasDerivAt_id x).add_const c
  convert hh.inv hc.ne' using 1
  · funext w
    exact one_div _
  · rw [neg_div, one_div]

theorem hasDeriv_gp {z : ℝ} (hz : 0 < z) : HasDerivAt gp (gpp z) z := by
  have h1 := (shifted_inv_deriv (x:=z) 1 (by positivity)).const_mul 2
  have h0 : HasDerivAt (fun w : ℝ => 1/w) (-(1/z^2)) z := by
    simpa only [add_zero] using shifted_inv_deriv (x:=z) 0 (by simpa)
  have h2 := shifted_inv_deriv (x:=z) 2 (by positivity)
  have h : gp = (fun z : ℝ => 2 * (1/(z+1)) - 1/z - 1/(z+2)) := by
    funext w
    unfold gp
    ring
  rw [h]
  convert (h1.sub h0).sub h2 using 1
  · unfold gpp
    ring

theorem antitone_g : StrictAntiOn g (Ioi (0 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun _ hz => (hasDeriv_g hz).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ioi] at hz
    have hp : 0 < z := hz
    rw [(hasDeriv_g hp).deriv]
    have he : gp z = -2/(z*(z+1)*(z+2)) := by
      unfold gp
      field_simp; ring
    rw [he]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem convex_g : StrictConvexOn ℝ (Ioi (0 : ℝ)) g := by
  apply strictConvexOn_of_deriv2_pos (convex_Ioi _)
  · exact fun _ hz => (hasDeriv_g hz).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ioi] at hz
    have hp : 0 < z := hz
    change 0 < deriv (deriv g) z
    have hEq : deriv g =ᶠ[𝓝 z] gp := by
      filter_upwards [Ioi_mem_nhds hp] with w hw
      exact (hasDeriv_g hw).deriv
    rw [hEq.deriv_eq, (hasDeriv_gp hp).deriv]
    have he : gpp z = (6*z^2+12*z+4)/(z^2*(z+1)^2*(z+2)^2) := by
      unfold gpp
      field_simp; ring
    rw [he]
    positivity

noncomputable def sumAt (t z : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), g (z + k*t)

noncomputable def value (t z : ℝ) : ℝ :=
  Real.log (Real.Gamma (z/t)) + Real.log (Real.Gamma ((z+2)/t))
    - 2 * Real.log (Real.Gamma ((z+1)/t))

theorem sum_tendsto {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    Tendsto (sumAt t z) atTop (𝓝 (value t z)) := by
  have h0 := Real.BohrMollerup.tendsto_log_gamma (x:=z/t) (by positivity)
  have h1 := Real.BohrMollerup.tendsto_log_gamma (x:=(z+1)/t) (by positivity)
  have h2 := Real.BohrMollerup.tendsto_log_gamma (x:=(z+2)/t) (by positivity)
  have lim := (h0.add h2).sub (h1.const_mul (2:ℝ))
  apply lim.congr
  intro n
  have hlog (w : ℝ) (hw : 0 < w) (k : ℕ) :
      Real.log (w/t + k) = Real.log (w+k*t) - Real.log t := by
    rw [show w/t + (k:ℝ) = (w+k*t)/t by field_simp]
    exact Real.log_div (by positivity : w+(k:ℝ)*t ≠ 0) ht.ne'
  have hpt (k : ℕ) :
      g (z+(k:ℝ)*t) =
        2*Real.log ((z+1)/t+k) - Real.log (z/t+k) - Real.log ((z+2)/t+k) := by
    rw [hlog z hz, hlog (z+1) (by positivity), hlog (z+2) (by positivity), g]
    rw [show z+1+(k:ℝ)*t=z+(k:ℝ)*t+1 by ring,
      show z+2+(k:ℝ)*t=z+(k:ℝ)*t+2 by ring]
    ring
  rw [sumAt, Finset.sum_congr rfl (fun k _ => hpt k)]
  simp only [Real.BohrMollerup.logGammaSeq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcancel : z/t + (z+2)/t = 2*((z+1)/t) := by
    field_simp
    ring
  linear_combination Real.log n * hcancel

theorem g_eq_log {z : ℝ} (hz : 0 < z) :
    g z = Real.log (1 + 1/(z*(z+2))) := by
  unfold g
  have hpow : Real.log ((z+1)^2) = 2*Real.log (z+1) := Real.log_pow _ 2
  rw [← hpow, sub_sub, ← Real.log_mul hz.ne' (by positivity : z+2 ≠ 0)]
  rw [← Real.log_div (by positivity : (z+1)^2 ≠ 0) (by positivity : z*(z+2) ≠ 0)]
  congr 1
  field_simp
  ring

theorem g_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ g z := by
  rw [g_eq_log hz]
  exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))

theorem g_upper {z : ℝ} (hz : 0 < z) : g z ≤ 1/z^2 := by
  rw [g_eq_log hz]
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1/(z*(z+2)))
  calc
    _ ≤ 1/(z*(z+2)) := by linarith
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith

theorem sum_upper {t z : ℝ} (ht : 0 < t) (hz : 0 < z) (n : ℕ) :
    sumAt t z n ≤ 1/z^2 + (1/t)*(1/z - 1/(z+n*t)) := by
  induction n with
  | zero => simpa [sumAt] using g_upper hz
  | succ n ih =>
    have hu : 0 < z+(n:ℝ)*t := by positivity
    have hv : 0 < z+(n:ℝ)*t+t := by positivity
    have hnext : g (z+(n:ℝ)*t+t) ≤ (1/t)*(1/(z+(n:ℝ)*t) - 1/(z+(n:ℝ)*t+t)) := by
      calc
        _ ≤ 1/(z+(n:ℝ)*t+t)^2 := g_upper hv
        _ ≤ 1/((z+(n:ℝ)*t)*(z+(n:ℝ)*t+t)) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          nlinarith [mul_nonneg ht.le hv.le]
        _ = _ := by field_simp; ring
    rw [sumAt, Finset.sum_range_succ]
    change sumAt t z n + g (z+((n+1:ℕ):ℝ)*t) ≤ _
    rw [Nat.cast_add, Nat.cast_one, show z+((n:ℝ)+1)*t=z+(n:ℝ)*t+t by ring]
    linarith

theorem value_upper {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    value t z ≤ 1/z^2 + 1/(t*z) := by
  apply le_of_tendsto (sum_tendsto ht hz)
  filter_upwards with n
  have hn : 0 ≤ (1/t)*(1/(z+(n:ℝ)*t)) := by positivity
  have hu := sum_upper ht hz n
  rw [mul_sub] at hu
  rw [one_div_mul_one_div] at hu
  linarith

theorem g_le_value {t z : ℝ} (ht : 0 < t) (hz : 0 < z) :
    g z ≤ value t z := by
  apply ge_of_tendsto (sum_tendsto ht hz)
  filter_upwards with n
  unfold sumAt
  have hpoint : 0 ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  simpa using (Finset.single_le_sum
    (f := fun k : ℕ => g (z+k*t))
    (fun i _ => g_nonneg (by positivity)) hpoint)

theorem value_antitone {t : ℝ} (ht : 0 < t) : StrictAntiOn (value t) (Ioi 0) := by
  intro z hz w hw hzw
  have hz' : 0 < z := hz
  have hw' : 0 < w := hw
  let δ := g z - g w
  have hd : 0 < δ := sub_pos.mpr (antitone_g hz hw hzw)
  have hsum (n : ℕ) : δ ≤ sumAt t z n - sumAt t w n := by
    unfold sumAt
    rw [← Finset.sum_sub_distrib]
    have hpoint : 0 ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    have h := Finset.single_le_sum
      (f := fun k : ℕ => g (z+k*t) - g (w+k*t))
      (fun i _ => sub_nonneg.mpr (antitone_g.antitoneOn (by apply Set.mem_Ioi.mpr; positivity)
        (by apply Set.mem_Ioi.mpr; positivity) (by linarith))) hpoint
    simpa [δ] using h
  have hlim := (sum_tendsto ht hz').sub (sum_tendsto ht hw')
  have h := ge_of_tendsto hlim (Eventually.of_forall hsum)
  change δ ≤ value t z - value t w at h
  linarith

theorem value_strict_mix {s t z w a b : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hz : 0 < z) (hw : 0 < w)
    (hst : s ≠ t) (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) :
    value (a*s+b*t) (a*z+b*w) < a*value s z + b*value t w := by
  let gap (k : ℕ) := a*g (z+k*s) + b*g (w+k*t) -
    g ((a*z+b*w)+k*(a*s+b*t))
  have harg (k : ℕ) :
      (a*z+b*w)+(k:ℝ)*(a*s+b*t) = a*(z+k*s)+b*(w+k*t) := by ring
  have haff (k : ℕ) : 0 ≤ gap k := by
    dsimp only [gap]
    rw [harg]
    exact sub_nonneg.mpr (convex_g.convexOn.2 (by apply Set.mem_Ioi.mpr; positivity)
      (by apply Set.mem_Ioi.mpr; positivity) ha.le hb.le hab)
  have hspecific (k : ℕ) (hne : z+k*s ≠ w+k*t) : 0 < gap k := by
    dsimp only [gap]
    rw [harg]
    exact sub_pos.mpr (convex_g.2 (by apply Set.mem_Ioi.mpr; positivity) (by apply Set.mem_Ioi.mpr; positivity)
      hne ha hb hab)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 0 < gap k := by
    by_cases hzw : z = w
    · exact ⟨1, hspecific 1 (by simpa [hzw] using hst)⟩
    · exact ⟨0, hspecific 0 (by simpa using hzw)⟩
  have hbound : ∀ᶠ n : ℕ in atTop,
      gap k ≤ a*sumAt s z n + b*sumAt t w n - sumAt (a*s+b*t) (a*z+b*w) n := by
    filter_upwards [eventually_ge_atTop k] with n hn
    have hm : k ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    have h := Finset.single_le_sum (fun i _ => haff i) hm
    simpa [gap, sumAt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] using h
  have hlim := (((sum_tendsto hs hz).const_mul a).add
    ((sum_tendsto ht hw).const_mul b)).sub
    (sum_tendsto (show 0 < a*s+b*t by positivity) (show 0 < a*z+b*w by positivity))
  have h := ge_of_tendsto hlim hbound
  change gap k ≤ a*value s z+b*value t w-value (a*s+b*t) (a*z+b*w) at h
  linarith

theorem value_continuous {t : ℝ} (ht : 0 < t) :
    ContinuousOn (value t) (Ioi 0) := by
  intro z hz
  have hz' : 0 < z := hz
  have hcomp (a : ℝ) (ha : 0 ≤ a) :
      ContinuousAt (fun w => Real.log (Real.Gamma ((w+a)/t))) z := by
    have harg : 0 < (z+a)/t := by positivity
    have hgamma : ContinuousAt Real.Gamma ((z+a)/t) :=
      (Real.differentiableAt_Gamma (fun n => by
        have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
        linarith)).continuousAt
    have hlog := Real.continuousAt_log (Real.Gamma_pos_of_pos harg).ne'
    have haff : ContinuousAt (fun w : ℝ => (w+a)/t) z := by fun_prop (disch := exact ht.ne')
    change ContinuousAt ((Real.log ∘ Real.Gamma) ∘ (fun w : ℝ => (w+a)/t)) z
    exact ContinuousAt.comp (x:=z) (hlog.comp hgamma) haff
  have h₀ : ContinuousAt (fun w => Real.log (Real.Gamma (w/t))) z := by
    simpa using hcomp 0 (by norm_num)
  exact ((h₀.add (hcomp 2 (by norm_num))).sub
    ((continuousAt_const (y:=(2:ℝ))).mul (hcomp 1 (by norm_num)))).continuousWithinAt

theorem exists_root {t : ℝ} (ht : 0 < t) :
    ∃ z, 0 < z ∧ value t z = Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let b : ℝ := 2 + (1+1/t)/Real.log 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : (1/4:ℝ) ≤ b := by
    dsimp [b]
    have hnon : 0 ≤ (1+1/t)/Real.log 2 := by positivity
    linarith
  have hleft : Real.log 2 ≤ value t (1/4) := by
    apply le_trans _ (g_le_value ht (by norm_num))
    rw [g_eq_log (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hb1 : 1 ≤ b := by linarith [show 0 ≤ (1+1/t)/Real.log 2 by positivity,
    show b = 2+(1+1/t)/Real.log 2 by rfl]
  have hbig : (1+1/t) ≤ b*Real.log 2 := by
    have hprod : b*Real.log 2 = 2*Real.log 2 + (1+1/t) := by
      dsimp [b]
      field_simp
    linarith
  have hright : value t b ≤ Real.log 2 := by
    apply le_trans (value_upper ht hb)
    have hsingle : 1/b^2 ≤ 1/b := by
      apply div_le_div_of_nonneg_left (by norm_num) hb
      nlinarith
    have hs : 1/b+1/(t*b) ≤ Real.log 2 := by
      rw [← one_div_mul_one_div, show 1/b+1/t*(1/b)=(1+1/t)/b by ring]
      exact (div_le_iff₀ hb).2 (by linarith only [hbig, mul_comm b (Real.log 2)])
    linarith
  have hcont : ContinuousOn (value t) (Icc ((1:ℝ)/4) b) :=
    (value_continuous ht).mono fun _ hz => lt_of_lt_of_le (by norm_num) hz.1
  obtain ⟨z, hz, heq⟩ := intermediate_value_Icc' hab hcont ⟨hright, hleft⟩
  exact ⟨z, lt_of_lt_of_le (by norm_num) hz.1, heq⟩

noncomputable def root (t : ℝ) : ℝ :=
  if ht : 0 < t then Classical.choose (exists_root ht) else 0

theorem root_spec {t : ℝ} (ht : 0 < t) :
    0 < root t ∧ value t (root t) = Real.log 2 := by
  rw [root, dite_eq_left ht]
  exact Classical.choose_spec (exists_root ht)

noncomputable def h (x : ℝ) : ℝ := x * root (1/x)

theorem h_pos {x : ℝ} (hx : 0 < x) : 0 < h x :=
  mul_pos hx (root_spec (by positivity)).1

theorem value_as_gamma {x y : ℝ} (hx : 0 < x) :
    value (1/x) (y/x) =
      Real.log (Real.Gamma y) + Real.log (Real.Gamma (2*x+y))
        - 2 * Real.log (Real.Gamma (x+y)) := by
  have h0 : y/x/(1/x)=y := by field_simp
  have h1 : (y/x+1)/(1/x)=x+y := by field_simp; ring
  have h2 : (y/x+2)/(1/x)=2*x+y := by field_simp; ring
  rw [value, h0, h1, h2]

theorem gamma_equiv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    value (1/x) (y/x) = Real.log 2 ↔
      2 * Real.Gamma (x+y)^2 = Real.Gamma y * Real.Gamma (2*x+y) := by
  rw [value_as_gamma hx]
  have h₀ : 0 < Real.Gamma y := Real.Gamma_pos_of_pos hy
  have h₁ : 0 < Real.Gamma (x+y) := Real.Gamma_pos_of_pos (by positivity)
  have h₂ : 0 < Real.Gamma (2*x+y) := Real.Gamma_pos_of_pos (by positivity)
  have hpow : Real.log (Real.Gamma (x+y)^2) = 2*Real.log (Real.Gamma (x+y)) :=
    Real.log_pow _ 2
  have lhs : Real.log (2 * Real.Gamma (x+y)^2) =
      Real.log 2 + 2*Real.log (Real.Gamma (x+y)) := by
    rw [Real.log_mul (by norm_num) (by positivity), hpow]
  have rhs : Real.log (Real.Gamma y * Real.Gamma (2*x+y)) =
      Real.log (Real.Gamma y) + Real.log (Real.Gamma (2*x+y)) :=
    Real.log_mul h₀.ne' h₂.ne'
  constructor
  · intro heq
    apply Real.strictMonoOn_log.injOn
    · apply Set.mem_Ioi.mpr
      positivity
    · apply Set.mem_Ioi.mpr
      positivity
    · rw [lhs, rhs]
      linarith
  · intro heq
    have hl := congrArg Real.log heq
    rw [lhs, rhs] at hl
    linarith

theorem h_root {x y : ℝ} (hx : 0 < x) :
    (0 < y ∧ 2*Real.Gamma (x+y)^2 = Real.Gamma y * Real.Gamma (2*x+y)) ↔ y=h x := by
  have hx' : 0 < 1/x := by positivity
  have hr := root_spec hx'
  constructor
  · rintro ⟨hy, heq⟩
    have hyx : 0 < y/x := by positivity
    have hp := (gamma_equiv hx hy).mpr heq
    have hmatch : y/x = root (1/x) :=
      (value_antitone hx').injOn hyx hr.1 (hp.trans hr.2.symm)
    rw [h, ← hmatch]
    field_simp
  · rintro rfl
    refine ⟨h_pos hx, (gamma_equiv hx (h_pos hx)).mp ?_⟩
    have heq : h x/x=root (1/x) := by rw [h]; field_simp
    rw [heq, hr.2]

theorem h_strict_convex : StrictConvexOn ℝ (Ioi 0) h := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  let z := a*x+b*y
  have hz : 0 < z := by dsimp [z]; positivity
  let u := a*x/z
  let v := b*y/z
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have huv : u+v=1 := by
    dsimp [u,v]
    rw [← add_div]
    exact div_self hz.ne'
  have ht : 1/x ≠ 1/y := by simpa [one_div] using hxy
  have hrx := root_spec (show 0 < 1/x by positivity)
  have hry := root_spec (show 0 < 1/y by positivity)
  have hrz := root_spec (show 0 < 1/z by positivity)
  have hm := value_strict_mix (show 0 < 1/x by positivity)
    (show 0 < 1/y by positivity) hrx.1 hry.1 ht hu hv huv
  let r := u*root (1/x)+v*root (1/y)
  have hr : 0 < r := add_pos (mul_pos hu hrx.1) (mul_pos hv hry.1)
  have hid : u*(1/x)+v*(1/y)=1/z := by
    have hax : u*(1/x)=a/z := by dsimp [u]; field_simp
    have hby : v*(1/y)=b/z := by dsimp [v]; field_simp
    rw [hax, hby, ← add_div, hab]
  rw [hid, hrx.2, hry.2, ← add_mul, huv, one_mul] at hm
  change value (1/z) r < Real.log 2 at hm
  rw [← hrz.2] at hm
  have hlt : root (1/z) < r := by
    by_contra! hge
    exact (not_le_of_gt hm) ((value_antitone (by positivity : 0 < 1/z)).antitoneOn hr hrz.1 hge)
  have hscale : z*r = a*h x+b*h y := by
    dsimp [r,u,v,h]
    field_simp
  change h z < a*h x+b*h y
  rw [← hscale, h]
  exact mul_lt_mul_of_pos_left hlt hz

end GammaRoot
