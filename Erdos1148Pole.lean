import Erdos1148Analysis
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.Deriv.ZPow

namespace Erdos1148
open Finset Filter
open scoped Topology

/-- Positivity of the Taylor coefficients before subtracting the pole gives
a quantitative lower bound for the residue. All hypotheses are real. -/
theorem positive_pole_estimate (a : ℕ → ℝ) {t H G M : ℝ} {K : ℕ} (kp : 0<K)
    (t1 : 1<t) (tu : t≤9/8) (mp : 0≤M)
    (coeff : ∀ j, |a j|≤M/(3/2:ℝ)^j) (total : HasSum (fun j => a j*t^j) G)
    (first : 1≤a 0+H) (nonneg : ∀ j, 0≤a j+H) (sign : G≤H/(t-1))
    (tail : 4*M*(3/4:ℝ)^K≤1/2) : (t-1)/2≤H*t^K := by
  let b (j : ℕ) := a j*t^j
  have major (j : ℕ) : |b j|≤M*(3/4:ℝ)^j := by
    dsimp [b]
    rw [abs_mul,abs_of_nonneg (pow_nonneg (by linarith : 0≤t) _)]
    calc |a j| *t^j ≤ (M/(3/2:ℝ)^j)*t^j := mul_le_mul_of_nonneg_right (coeff _) (pow_nonneg (by linarith : 0≤t) _)
         _ = M*(t/(3/2))^j := by rw [div_pow t (3/2:ℝ)]; ring
         _ ≤ M*(3/4:ℝ)^j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (by linarith : 0≤t) (by norm_num)) (by linarith) _) mp
  have err : |∑' i, b (i+K)|≤4*M*(3/4:ℝ)^K := by
    let r : ℝ := 3/4
    have sum := ((hasSum_geometric_of_lt_one (by norm_num : 0≤r) (by norm_num : r<1)).mul_left (M*r^K))
    have small (i : ℕ) : |b (i+K)| ≤ M*r^K*r^i := by
      have h := major (i+K)
      simpa only [r,pow_add,mul_left_comm,mul_assoc,mul_comm] using h
    have ab := sum.summable.of_nonneg_of_le (fun i => abs_nonneg _) small
    calc |∑' i, b (i+K)| ≤ ∑' i, |b (i+K)| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun i => b (i+K)) (by simpa only [Real.norm_eq_abs] using ab)
         _ ≤ M*r^K*(1-r)⁻¹ := by rw [←sum.tsum_eq]; exact ab.tsum_le_tsum small sum.summable
         _ = _ := by dsimp [r]; ring
  have prefixBound : 1≤∑ i ∈ range K, (a i+H)*t^i := by
    have h := Finset.single_le_sum (s := range K) (f := fun j => (a j+H)*t^j)
      (fun j _ => mul_nonneg (nonneg j) (pow_nonneg (by linarith : 0≤t) _)) (Finset.mem_range.mpr kp)
    exact first.trans (by simpa using h)
  simp_rw [add_mul,Finset.sum_add_distrib,←Finset.mul_sum] at prefixBound
  have decomp : ∑ i ∈ range K, b i + ∑' i, b (i+K)=G :=
    (total.summable.sum_add_tsum_nat_add K).trans total.tsum_eq
  have bnd : -(4*M*(3/4:ℝ)^K)≤∑' i, b (i+K) := (abs_le.mp err).1
  change 1≤(∑ i ∈ range K, b i)+H*(∑ i ∈ range K, t^i) at prefixBound
  have gsum := geom_sum_mul t K
  have h : 1/2≤H/(t-1)+H*(∑ i ∈ range K, t^i) := by linarith
  have w := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr t1.le)
  rw [add_mul,div_mul_cancel₀ _ (sub_pos.mpr t1).ne',mul_assoc,gsum] at w
  linarith

#print axioms positive_pole_estimate
end Erdos1148

namespace Erdos1148
open Metric Set Complex Filter Finset
open scoped Topology

noncomputable def leftTaylor (F : ℂ → ℂ) (j : ℕ) : ℝ :=
  (((-1:ℂ)^j*iteratedDeriv j F 2)/(j.factorial:ℂ)).re

private theorem leftTaylor_bound {G : ℂ → ℂ} (hol : Differentiable ℂ G) {M : ℝ}
    (bd : ∀ z ∈ sphere (2:ℂ) (3/2), ‖G z‖≤M) (j : ℕ) : |leftTaylor G j|≤M/(3/2:ℝ)^j := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (by norm_num : (0:ℝ)<3/2)
    (hol.diffContOnCl (s := ball 2 (3/2))) bd
  apply (Complex.abs_re_le_norm _).trans
  simp only [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity)).mpr
  calc _ ≤ _ := h
       _ = _ := by ring

private theorem leftTaylor_sum {G : ℂ → ℂ} (hol : Differentiable ℂ G) {t : ℝ} (ht : 0<t) (tu : t<3/2) :
    HasSum (fun j => leftTaylor G j*t^j) (G (2-(t:ℂ))).re := by
  have inside : 2-(t:ℂ) ∈ ball (2:ℂ) (3/2) := by
    rw [mem_ball_iff_norm]; simpa [sub_sub_cancel_left,abs_of_pos ht] using tu
  have h := Complex.hasSum_taylorSeries_on_ball hol.differentiableOn inside
  apply (Complex.hasSum_re h).congr_fun
  intro j
  simp only [leftTaylor,smul_eq_mul,show 2-(t:ℂ)-2= -(t:ℂ) by ring,neg_eq_neg_one_mul (t:ℂ),mul_pow]
  rw [show ((j.factorial:ℂ)⁻¹*((-1:ℂ)^j*(t:ℂ)^j*iteratedDeriv j G 2))=
    (((-1:ℂ)^j*iteratedDeriv j G 2)/(j.factorial:ℂ))*(t^j:ℝ) by push_cast; ring]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

/-- Cauchy's estimate at 2 together with a one-sided value to the left of
1 forces a lower bound on the residue subtracted from the Dirichlet series. -/
theorem disk_pole_estimate {G : ℂ → ℂ} (hol : Differentiable ℂ G) {t H M : ℝ} {K : ℕ} (kp : 0<K)
    (t1 : 1<t) (tu : t≤9/8) (mp : 0≤M) (bd : ∀ z ∈ sphere (2:ℂ) (3/2), ‖G z‖≤M)
    (first : 1≤leftTaylor G 0+H) (nonneg : ∀ j, 0≤leftTaylor G j+H)
    (sign : (G (2-(t:ℂ))).re≤H/(t-1)) (tail : 4*M*(3/4:ℝ)^K≤1/2) :
    (t-1)/2≤H*t^K :=
  positive_pole_estimate _ kp t1 tu mp (leftTaylor_bound hol bd)
    (leftTaylor_sum hol (by linarith) (by linarith)) first nonneg sign tail

#print axioms disk_pole_estimate
end Erdos1148

namespace Erdos1148
open Complex Metric Set Filter
open scoped Topology ComplexOrder

noncomputable def poleZeta : ℂ → ℂ := Function.update (fun z : ℂ => (z-1)*riemannZeta z) 1 1

@[simp] theorem poleZeta_one : poleZeta 1=1 := by simp [poleZeta]

theorem poleZeta_hol : Differentiable ℂ poleZeta := by
  have away (z : ℂ) (ne : z≠1) : DifferentiableAt ℂ poleZeta z := by
    have eq : poleZeta =ᶠ[𝓝 z] (fun z : ℂ => (z-1)*riemannZeta z) := by
      filter_upwards [eventually_ne_nhds ne] with w wn
      exact Function.update_of_ne wn _ _
    exact eq.differentiableAt_iff.mpr ((differentiableAt_id.sub_const _).mul (differentiableAt_riemannZeta ne))
  intro z
  rcases ne_or_eq z 1 with ne|rfl
  · exact away z ne
  · apply (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact away t ht
    · simpa only [poleZeta,continuousAt_update_same] using riemannZeta_residue_one

theorem poleZeta_bound : ∃ C : ℝ, 1≤C ∧ ∀ z ∈ sphere (2:ℂ) (3/2), ‖poleZeta z‖≤C := by
  obtain ⟨C,b⟩ := (isCompact_sphere (2:ℂ) (3/2)).exists_bound_of_continuousOn poleZeta_hol.continuous.continuousOn
  exact ⟨max 1 C,le_max_left ..,fun z hz => (b z hz).trans (le_max_right ..)⟩

private theorem dslope_eq_div (P : ℂ → ℂ) {z : ℂ} (ne : z≠1) :
    dslope P 1 z=(P z-P 1)/(z-1) := by rw [dslope_of_ne P ne,slope_def_module,smul_eq_mul,div_eq_inv_mul]

private theorem pole_derivative (H : ℝ) (j : ℕ) :
    iteratedDeriv j (fun z : ℂ => (H:ℂ)*(z-1)⁻¹) 2=(H:ℂ)*((-1:ℂ)^j*j.factorial) := by
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_sub_const j (Inv.inv : ℂ → ℂ) 1,
    iteratedDeriv_eq_iterate]
  dsimp only
  rw [iter_deriv_inv]
  norm_num

private theorem full_coefficients {P : ℂ → ℂ} (hol : Differentiable ℂ P) {H : ℝ} (one : P 1=(H:ℂ))
    {f : ℕ → ℂ} (nn : 0≤f) (unit : f 1=1)
    (summ : ∀ s : ℂ, 1<s.re → LSeriesSummable f s)
    (ser : ∀ s : ℂ, 1<s.re → P s=(s-1)*LSeries f s) :
    (1≤leftTaylor (dslope P 1) 0+H) ∧ ∀ j, 0≤leftTaylor (dslope P 1) j+H := by
  let G := dslope P 1
  let pole := fun z : ℂ => (H:ℂ)*(z-1)⁻¹
  have gh : Differentiable ℂ G := differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hol.differentiableOn)
  have near : LSeries f =ᶠ[𝓝 (2:ℂ)] (G+pole) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show 1<(2:ℂ).re by norm_num)] with s hs
    have ne : s≠1 := by rintro rfl; exact lt_irrefl _ hs
    simp only [G,pole,Pi.add_apply,dslope_eq_div P ne,one,ser s hs]
    field_simp [sub_ne_zero.mpr ne]
    ring
  have coef (j : ℕ) : leftTaylor G j+H=leftTaylor (LSeries f) j := by
    have ph : ContDiffAt ℂ (j:WithTop ℕ∞) pole 2 := by
      exact contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).inv (by norm_num : (2:ℂ)-1≠0))
    unfold leftTaylor
    rw [near.iteratedDeriv_eq j,iteratedDeriv_add gh.contDiff.contDiffAt ph,pole_derivative]
    have fac : (j.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
    have signs : (-1:ℂ)^j*(-1:ℂ)^j=1 := by rw [←mul_pow]; simp
    have eq : (-1:ℂ)^j*(iteratedDeriv j G 2+H*((-1:ℂ)^j*j.factorial))/j.factorial =
      (-1:ℂ)^j*iteratedDeriv j G 2/j.factorial+(H:ℂ) := by
      field_simp
      linear_combination (H:ℂ)*j.factorial*signs
    rw [eq,Complex.add_re,Complex.ofReal_re]
  have ac := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun y hy => summ (y:ℂ) (show (1:ℝ)<y from hy))
  have ac2 : LSeries.abscissaOfAbsConv f < (2:ℝ) := ac.trans_lt (by exact_mod_cast (by norm_num : (1:ℝ)<2))
  constructor
  · rw [coef 0]
    have lt := (summ 2 (by norm_num)).le_tsum 1 (fun n _ => LSeries.term_nonneg (nn n) (2:ℝ))
    simp only [LSeries.term_def,one_ne_zero,if_false,Nat.cast_one,one_cpow,div_one,unit] at lt
    simpa [leftTaylor,LSeries,LSeries.term_def] using (Complex.le_def.mp lt).1
  · intro j; rw [coef j]
    have pos := LSeries.iteratedDeriv_alternating nn ac2 j
    have pj := (Complex.le_def.mp pos).1
    unfold leftTaylor
    rw [←Complex.ofReal_natCast,Complex.div_ofReal_re]
    exact div_nonneg (by simpa using pj) (by positivity)

theorem pole_sphere_geometry {z : ℂ} (hz : z ∈ sphere (2:ℂ) (3/2)) :
    1/2≤z.re ∧ ‖z‖≤4 ∧ 1/2≤‖z-1‖ := by
  have h : ‖z-2‖=3/2 := by simpa only [Metric.mem_sphere,dist_eq_norm] using hz
  have a := (2-z).re_le_norm
  rw [norm_sub_rev,h] at a
  have b := norm_add_le (z-2) (2:ℂ)
  have c := norm_sub_le (z-1) (1:ℂ)
  rw [sub_add_cancel,h] at b
  rw [show z-1-1=z-2 by ring,h] at c
  norm_num at a b c
  exact ⟨by linarith,by linarith,by linarith⟩

theorem positive_series_pole {P : ℂ → ℂ} (hol : Differentiable ℂ P) {H M t : ℝ} {K : ℕ}
    (one : P 1=(H:ℂ)) (bound1 : ‖P 1‖≤M) (bound : ∀ z ∈ sphere (2:ℂ) (3/2), ‖P z‖≤M)
    {f : ℕ → ℂ} (nn : 0≤f) (unit : f 1=1) (summ : ∀ s : ℂ, 1<s.re → LSeriesSummable f s)
    (ser : ∀ s : ℂ, 1<s.re → P s=(s-1)*LSeries f s)
    (kp : 0<K) (t1 : 1<t) (tu : t≤9/8) (sign : 0≤(P (2-(t:ℂ))).re)
    (tail : 4*(4*M)*(3/4:ℝ)^K≤1/2) : (t-1)/2≤H*t^K := by
  have coeff := full_coefficients hol one nn unit summ ser
  have gh := differentiableOn_univ.mp ((Complex.differentiableOn_dslope (c := (1:ℂ)) univ_mem).mpr hol.differentiableOn)
  apply disk_pole_estimate gh kp t1 tu (by linarith [norm_nonneg (P 1)] : 0≤4*M) ?_ coeff.1 coeff.2 ?_ tail
  · intro z hz
    have lb := (pole_sphere_geometry hz).2.2
    have dp : 0<‖z-1‖ := by linarith
    rw [dslope_eq_div P (fun h => by simp [h] at dp),norm_div,div_le_iff₀ dp]
    have up := (norm_sub_le (P z) (P 1)).trans (add_le_add (bound z hz) bound1)
    nlinarith [mul_nonneg (le_trans (norm_nonneg _) bound1) (show 0≤‖z-1‖-1/2 by linarith)]
  · have ne : 2-(t:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [dslope_eq_div P ne,one,show 2-(t:ℂ)-1=((1-t:ℝ):ℂ) by push_cast; ring,Complex.div_ofReal_re,
      Complex.sub_re,Complex.ofReal_re]
    rw [show 1-t= -(t-1) by ring,div_neg,←neg_div,div_le_div_iff_of_pos_right (by linarith)]
    linarith

#print axioms positive_series_pole
end Erdos1148

namespace Erdos1148
open Complex Metric Filter Set
open scoped Topology

noncomputable abbrev siegelExponent : ℝ := (131072:ℝ)⁻¹

private theorem scale_parameters {C : ℝ} (cp : 0<C) : ∃ D : ℕ, ∀ d : ℕ, D≤d →
    ∃ K : ℕ, 0<K ∧ 4*(4*(C*(d:ℝ)^2))*(3/4:ℝ)^K≤1/2 ∧
    ∀ t : ℝ, 1≤t → t^(32*131072:ℕ)≤2 → t^K≤(d:ℝ)^siegelExponent := by
  refine ⟨max 2 ⌈256*C⌉₊,fun d hd => ?_⟩
  have d2 : 2≤d := le_trans (le_max_left ..) hd
  have big : 256*C≤(d:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right ..) hd)
  let j := d.log2
  let u : ℝ := 2^j
  have up : 0<u := by positivity
  have lo : u≤d := by dsimp [u,j]; exact_mod_cast Nat.log2_self_le (by omega : d≠0)
  have hi : (d:ℝ)<u*2 := by
    dsimp [u,j]; rw [←pow_succ]; exact_mod_cast Nat.lt_log2_self (n := d)
  have jp : 0<j := by
    by_contra bad
    have z : j=0 := by omega
    simp [u,z] at hi
    omega
  refine ⟨32*j,by omega,?_,?_⟩
  · have decay : (3/4:ℝ)^(32*j) ≤ (u^3)⁻¹ := by
      rw [pow_mul]
      apply (pow_le_pow_left₀ (by positivity) (by norm_num : (3/4:ℝ)^32≤(2^3:ℝ)⁻¹) j).trans_eq
      rw [inv_pow,←pow_mul,show 3*j=j*3 by omega,pow_mul]
    have upper := mul_le_mul_of_nonneg_left decay (by positivity : 0≤4*(4*(C*(d:ℝ)^2)))
    apply upper.trans
    rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have ds := pow_le_pow_left₀ (Nat.cast_nonneg d) hi.le 2
    have bound : 128*C≤u := by linarith
    nlinarith [mul_le_mul_of_nonneg_left ds cp.le,mul_le_mul_of_nonneg_right bound (sq_nonneg u)]
  · intro t tp power
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num : (0:ℝ)<131072)).mpr
    rw [show (131072:ℝ)=((131072:ℕ):ℝ) by norm_num,Real.rpow_natCast] 
    have p := pow_le_pow_left₀ (by positivity) power j
    rw [←pow_mul,show (32*131072)*j=32*j*131072 by ring,pow_mul] at p
    exact p.trans lo

theorem common_pole_interval : ∃ T : ℝ, 1<T ∧ T≤9/8 ∧
    ∀ t : ℝ, 1≤t → t≤T → t^(32*131072:ℕ)≤2 ∧ 0<(poleZeta (2-(t:ℂ))).re := by
  have cont : Continuous (fun t : ℝ => (poleZeta (2-(t:ℂ))).re) :=
    continuous_re.comp (poleZeta_hol.continuous.comp (continuous_const.sub continuous_ofReal))
  have val : 0<(poleZeta (2-((1:ℝ):ℂ))).re := by norm_num
  have near : ∀ᶠ t : ℝ in 𝓝 1, t^(32*131072:ℕ)<2 ∧ 0<(poleZeta (2-(t:ℂ))).re :=
    ((continuous_id.pow _).continuousAt.eventually (gt_mem_nhds (by simp : (1:ℝ)^(32*131072:ℕ)<2))).and
      (cont.continuousAt.eventually (lt_mem_nhds val))
  obtain ⟨r,rp,hr⟩ := Metric.eventually_nhds_iff.mp near
  let δ := min (r/2) (1/8)
  have small := min_le_left (r/2) (1/8:ℝ)
  have cap := min_le_right (r/2) (1/8:ℝ)
  have pos : 0<δ := lt_min (by linarith) (by norm_num)
  refine ⟨1+δ,by linarith,by dsimp [δ]; linarith,fun t tl tu => ?_⟩
  have v := hr (y := t) (by rw [Real.dist_eq,abs_of_nonneg (by linarith)]; dsimp [δ] at tu; linarith)
  exact ⟨v.1.le,v.2⟩

theorem subpower_residue {C : ℝ} (cp : 0<C) : ∃ D : ℕ, ∀ d : ℕ, D≤d →
    ∀ (P : ℂ → ℂ) (H t : ℝ) (f : ℕ → ℂ), Differentiable ℂ P → P 1=(H:ℂ) →
    ‖P 1‖≤C*(d:ℝ)^2 → (∀ z ∈ sphere (2:ℂ) (3/2), ‖P z‖≤C*(d:ℝ)^2) →
    (∀ n, 0≤(f n).re ∧ (f n).im=0) → f 1=1 → (∀ s : ℂ, 1<s.re → LSeriesSummable f s) →
    (∀ s : ℂ, 1<s.re → P s=(s-1)*LSeries f s) →
    1<t → t≤9/8 → t^(32*131072:ℕ)≤2 → 0≤(P (2-(t:ℂ))).re →
    (t-1)/2≤H*(d:ℝ)^siegelExponent := by
  obtain ⟨D,hD⟩ := scale_parameters cp
  refine ⟨D,fun d hd P H t f hol one b1 bd nn unit summ ser t1 tu p sign => ?_⟩
  obtain ⟨K,kp,tail,b⟩ := hD d hd
  have a := positive_series_pole hol one b1 bd (f := f)
    (fun n => Complex.le_def.mpr ⟨(nn n).1,(nn n).2.symm⟩) unit summ ser kp t1 tu sign tail
  have hp : 0≤H := by
    by_contra! neg
    have := mul_neg_of_neg_of_pos neg (pow_pos (by linarith : 0<t) K)
    linarith
  exact a.trans (mul_le_mul_of_nonneg_left (b t t1.le p) hp)

#print axioms subpower_residue
end Erdos1148
