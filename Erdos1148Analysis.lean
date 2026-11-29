import Erdos1148Siegel
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.Convex

namespace Erdos1148
open Finset ArithmeticFunction Filter
open scoped Topology

noncomputable def quadraticCharMod (d : ℕ) [NeZero (4*d)] : DirichletCharacter ℂ (4*d) where
  toFun a := (quadraticValue d a.val:ℂ)
  map_one' := by rw [ZMod.val_one_eq_one_mod,←quadraticValue_mod]; simp
  map_mul' a b := by rw [ZMod.val_mul,←quadraticValue_mod,quadraticValue_mul,Int.cast_mul]
  map_nonunit' a non := by
    have z : quadraticValue d a.val=0 := by
      by_contra h
      have u := (ZMod.isUnit_iff_coprime a.val (4*d)).mpr (quadraticValue_coprime h)
      exact non (by simpa using u)
    simp [z]

theorem quadraticCharMod_apply (d : ℕ) [NeZero (4*d)] (n : ℕ) :
    quadraticCharMod d n=(quadraticValue d n:ℂ) := by
  change (quadraticValue d (n:ZMod (4*d)).val:ℂ)=_
  rw [ZMod.val_natCast,←quadraticValue_mod]

theorem quadraticCharMod_ne_one {d : ℕ} [NeZero (4*d)] (neg : ∃ n, quadraticValue d n= -1) :
    quadraticCharMod d≠1 := by
  obtain ⟨n,sign⟩ := neg
  have u := (ZMod.isUnit_iff_coprime n (4*d)).mpr (quadraticValue_coprime (by rw [sign]; decide))
  intro h
  have eq := quadraticCharMod_apply d n
  rw [h,MulChar.one_apply u,sign] at eq
  norm_num at eq

#print axioms quadraticCharMod_apply
end Erdos1148

namespace Erdos1148
open ArithmeticFunction Finset Complex Filter
open scoped Topology

noncomputable def Lχ (d : ℕ) (s : ℂ) : ℂ :=
  if h : 4*d=0 then 0 else @DirichletCharacter.LFunction (4*d) ⟨h⟩ (@quadraticCharMod d ⟨h⟩) s

theorem Lχ_eq (d : ℕ) [NeZero (4*d)] :
    Lχ d=DirichletCharacter.LFunction (quadraticCharMod d) := by
  funext s; simp [Lχ,NeZero.ne (4*d)]

theorem char_analytic {d : ℕ} (dp : 0<d) (neg : ∃ n, quadraticValue d n= -1) :
    Differentiable ℂ (Lχ d) := by
  have : NeZero (4*d) := ⟨by omega⟩
  rw [Lχ_eq]
  exact DirichletCharacter.differentiable_LFunction (quadraticCharMod_ne_one neg)

def asComplex (f : ArithmeticFunction ℤ) (n : ℕ) : ℂ := (f n:ℂ)

theorem Lχ_series (d : ℕ) [NeZero (4*d)] {s : ℂ} (hs : 1<s.re) :
    Lχ d s = LSeries (asComplex (quadraticArithmetic d)) s := by
  rw [Lχ_eq,DirichletCharacter.LFunction_eq_LSeries _ hs]
  exact LSeries_congr (fun {n} _ => quadraticCharMod_apply d n) _

theorem char_summable (d : ℕ) [NeZero (4*d)] {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (asComplex (quadraticArithmetic d)) s :=
  (LSeriesSummable_congr s (fun {n} _ => quadraticCharMod_apply d n)).mp
    ((quadraticCharMod d).LSeriesSummable_of_one_lt_re hs)

theorem absolute_product {f g : ArithmeticFunction ℤ} {s : ℂ} (fs : LSeriesSummable (asComplex f) s)
    (gs : LSeriesSummable (asComplex g) s) :
    LSeriesSummable (asComplex (f*g)) s ∧
    LSeries (asComplex (f*g)) s=LSeries (asComplex f) s * LSeries (asComplex g) s := by
  change LSeriesSummable ((↑(f*g):ArithmeticFunction ℂ) ·) s ∧
    LSeries ((↑(f*g):ArithmeticFunction ℂ) ·) s=_
  rw [intCoe_mul]
  exact ⟨LSeriesSummable_mul fs gs,LSeries_mul' fs gs⟩

theorem zeta_summable {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (asComplex (zeta : ArithmeticFunction ℤ)) s := by
  have eq : asComplex (zeta : ArithmeticFunction ℤ) = fun n => (zeta n : ℂ) := funext fun n => Int.cast_natCast _
  rw [eq]
  exact LSeriesSummable_zeta_iff.mpr hs

theorem zeta_series {s : ℂ} (hs : 1<s.re) :
    LSeries (asComplex (zeta : ArithmeticFunction ℤ)) s=riemannZeta s := by
  have eq : asComplex (zeta : ArithmeticFunction ℤ) = fun n => (zeta n : ℂ) := funext fun n => Int.cast_natCast _
  rw [eq]
  exact LSeries_zeta_eq_riemannZeta hs

/-- Identification of the ordered limit with the analytic continuation at 1. -/
theorem Lχ_one {d q : ℕ} (dp : 0<d) (neg : ∃ n, quadraticValue d n= -1)
    (cancel : ∀ n, |∑ i ∈ Icc 1 n, quadraticArithmetic d i|≤(q:ℤ)) :
    Lχ d 1=(quadraticLAtOne d:ℂ) := by
  have : NeZero (4*d) := ⟨by omega⟩
  obtain ⟨l,lim⟩ := harmonicPrefix_has_limit _ cancel
  have ll : quadraticLAtOne d=l := lim.limUnder_eq
  have unit (i : ℕ) : |quadraticArithmetic d i|≤1 := by
    change |quadraticValue d i|≤1
    rcases quadraticValue_trichotomy d i with h|h|h <;> simp [h]
  let f := quadraticArithmetic d*(zeta:ArithmeticFunction ℤ)
  have mean := hyperbola_mean_tendsto _ unit cancel lim
  have lifted : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, asComplex f k)/(n:ℂ)) atTop (𝓝 (l:ℂ)) := by
    apply mean.ofReal.congr
    intro n; simp only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_intCast,Complex.ofReal_natCast]; rfl
  have S (s : ℂ) (gt : 1<s.re) := absolute_product (char_summable d gt) (zeta_summable gt)
  have res := LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div lifted (fun s hs => (S s hs).1)
  have emb : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    change (x:ℂ)≠1
    exact fun eq => (ne_of_gt (show (1:ℝ)<x from hx)) (by exact_mod_cast eq)
  have zr := riemannZeta_residue_one.comp emb
  have lr := ((char_analytic dp neg 1).continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin emb))
  have common : Tendsto (fun s : ℝ => ((s:ℂ)-1)*LSeries (asComplex f) s) (𝓝[>] 1) (𝓝 (Lχ d 1)) := by
    have prod := zr.mul lr
    rw [one_mul] at prod
    apply prod.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 1<(s:ℂ).re := hs
    rw [(S s hs').2,←Lχ_series d hs',zeta_series hs']
    change ((s:ℂ)-1)*riemannZeta s*Lχ d s=_
    ring
  exact (tendsto_nhds_unique common (by simpa using res)).trans (congrArg (fun x : ℝ => (x:ℂ)) ll.symm)

theorem quadraticLAtOne_pos {d : ℕ} (sf : SquarefreeNat d) (fund : d%4=2 ∨ d%4=3) :
    0<quadraticLAtOne d := by
  have dp : 0<d := by omega
  have : NeZero (4*d) := ⟨by omega⟩
  have neg := quadraticValue_nonprincipal fund
  have nz := DirichletCharacter.LFunction_apply_one_ne_zero (quadraticCharMod_ne_one neg)
  rw [←Lχ_eq,Lχ_one dp neg (quadratic_partial_sum_bound fund)] at nz
  exact lt_of_le_of_ne (quadraticLAtOne_nonneg sf fund) (fun eq => nz (by simp [←eq]))

#print axioms quadraticLAtOne_pos
end Erdos1148

namespace Erdos1148
open ArithmeticFunction Finset Filter Complex MeasureTheory Asymptotics
open scoped Topology

noncomputable def partialFunction (d : ℕ) (t : ℝ) : ℂ := ∑ k ∈ Icc 1 ⌊t⌋₊, (quadraticValue d k:ℂ)

private theorem partial_bound {d q : ℕ} (can : ∀ n, |∑ i ∈ Icc 1 n, quadraticArithmetic d i|≤(q:ℤ)) (t : ℝ) :
    ‖partialFunction d t‖≤(q:ℝ) := by
  have h := can ⌊t⌋₊
  have e : partialFunction d t=((∑ i ∈ Icc 1 ⌊t⌋₊, quadraticArithmetic d i:ℤ):ℂ) := by
    simp [partialFunction,quadraticArithmetic]
  rw [e,Complex.norm_intCast]
  exact_mod_cast h

private theorem partial_vanish (d : ℕ) {t : ℝ} (lt : t<1) : partialFunction d t=0 := by
  have h : ⌊t⌋₊=0 := Nat.floor_eq_zero.mpr lt
  simp [partialFunction,h]

private theorem partial_mellin_eq (d : ℕ) (s : ℂ) :
    mellin (partialFunction d) (-s) =
      ∫ t in Set.Ioi (1:ℝ), partialFunction d t*(t:ℂ)^(-(s+1)) := by
  unfold mellin
  conv_rhs => rw [←integral_Ici_eq_integral_Ioi]
  have inc : Set.Ici (1:ℝ)⊆Set.Ioi 0 := by intro t ht; exact lt_of_lt_of_le zero_lt_one (show 1≤t from ht)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi inc (f := fun t : ℝ => (t:ℂ)^(-s-1) • partialFunction d t) (by
    intro t ht
    rw [partial_vanish d (lt_of_not_ge ht.2),smul_zero])]
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  simp [smul_eq_mul,neg_add_rev,mul_comm,sub_eq_add_neg,add_comm]

private theorem partial_mellin_hol {d q : ℕ} (can : ∀ n, |∑ i ∈ Icc 1 n, quadraticArithmetic d i|≤(q:ℤ))
    (s : ℂ) (sp : 0<s.re) : DifferentiableAt ℂ (fun z => z*mellin (partialFunction d) (-z)) s := by
  have localInt : LocallyIntegrableOn (partialFunction d) (Set.Ioi 0) := by
    have v := locallyIntegrableOn_mul_sum_Icc (fun k : ℕ => (quadraticValue d k:ℂ)) (m := 1) (a := 0)
      (le_refl _) (g := fun _ : ℝ => (1:ℂ)) (locallyIntegrableOn_const _)
    unfold partialFunction; simpa only [one_mul] using v.mono_set Set.Ioi_subset_Ici_self
  have top : partialFunction d =O[atTop] (fun x : ℝ => x^(-(0:ℝ))) :=
    Asymptotics.IsBigO.of_bound (q:ℝ) (Eventually.of_forall fun x => by simpa using partial_bound can x)
  have bot : partialFunction d =O[𝓝[>] 0] (fun x : ℝ => x^(-(-s.re-1))) := by
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [show Set.Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with x hx
    simp [partial_vanish d hx]
  have hol := mellin_differentiableAt_of_isBigO_rpow (s := -s) localInt top (by simpa using sp) bot (by simp)
  exact differentiableAt_id.mul (hol.comp s differentiableAt_id.neg)

theorem Lχ_integral {d q : ℕ} (dp : 0<d) (neg : ∃ n, quadraticValue d n= -1)
    (can : ∀ n, |∑ i ∈ Icc 1 n, quadraticArithmetic d i|≤(q:ℤ)) {s : ℂ} (sp : 0<s.re) :
    Lχ d s=s*∫ t in Set.Ioi (1:ℝ), partialFunction d t*(t:ℂ)^(-(s+1)) := by
  have : NeZero (4*d) := ⟨by omega⟩
  let U := {z : ℂ | 0<z.re}
  have op : IsOpen U := isOpen_lt continuous_const continuous_re
  have near : Lχ d =ᶠ[𝓝 (2:ℂ)] (fun z => z*mellin (partialFunction d) (-z)) := by
    filter_upwards [show {z : ℂ | 1<z.re} ∈ 𝓝 (2:ℂ) from (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)] with z hz
    have zp : 1<z.re := hz
    rw [Lχ_series d zp,partial_mellin_eq]
    apply LSeries_eq_mul_integral (asComplex (quadraticArithmetic d)) (r := 0) le_rfl (by linarith) (char_summable d zp)
    apply Asymptotics.IsBigO.of_bound (q:ℝ)
    filter_upwards with n
    simpa only [asComplex,quadraticArithmetic,ArithmeticFunction.coe_mk,partialFunction,Nat.floor_natCast,Real.rpow_zero,norm_one,mul_one] using partial_bound can n
  have right : AnalyticOnNhd ℂ (fun z => z*mellin (partialFunction d) (-z)) U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (partial_mellin_hol can z hz).differentiableWithinAt) op
  have eq := ((char_analytic dp neg).differentiableOn.analyticOnNhd op).eqOn_of_preconnected_of_eventuallyEq right
    (convex_halfSpace_re_gt 0).isPreconnected (show (2:ℂ)∈U by change 0<(2:ℂ).re; norm_num) near sp
  exact eq.trans (congrArg (s*·) (partial_mellin_eq d s))

theorem Lχ_disk_bound {d q : ℕ} (dp : 0<d) (neg : ∃ n, quadraticValue d n= -1)
    (can : ∀ n, |∑ i ∈ Icc 1 n, quadraticArithmetic d i|≤(q:ℤ))
    (z : ℂ) (re : 1/2≤z.re) (size : ‖z‖≤4) : ‖Lχ d z‖≤8*(q:ℝ) := by
  rw [Lχ_integral dp neg can (by linarith),norm_mul]
  have dom := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ)< -1) (by norm_num : (0:ℝ)<1)).const_mul (q:ℝ)
  have b := norm_integral_le_of_norm_le dom (f := fun t : ℝ => partialFunction d t*(t:ℂ)^(-(z+1))) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have tp : 1<t := ht
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact mul_le_mul (partial_bound can t) (Real.rpow_le_rpow_of_exponent_le tp.le (by simp; linarith))
      (by positivity) (by positivity))
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)] at b
  norm_num only [Real.one_rpow,neg_div,abs_one] at b
  calc _ ≤ 4*(↑q*2) := mul_le_mul size b (norm_nonneg _) (by norm_num)
       _ = _ := by ring

#print axioms Lχ_integral
#print axioms Lχ_disk_bound
end Erdos1148

namespace Erdos1148
open ArithmeticFunction Finset Filter Complex MeasureTheory
open scoped Topology

theorem Lχ_real {d q : ℕ} (dp : 0<d) (neg : ∃ n, quadraticValue d n= -1)
    (can : ∀ n, |∑ i ∈ Icc 1 n, quadraticArithmetic d i|≤(q:ℤ)) {s : ℝ} (sp : 0<s) :
    (Lχ d s).im=0 := by
  rw [Lχ_integral dp neg can (show 0<(s:ℂ).re from sp)]
  let f (t : ℝ) : ℝ := (∑ k ∈ Icc 1 ⌊t⌋₊, (quadraticValue d k:ℝ))*t^(-(s+1))
  have eq : (∫ t in Set.Ioi (1:ℝ), partialFunction d t*(t:ℂ)^(-((s:ℂ)+1)))=
      ∫ t in Set.Ioi (1:ℝ), (f t:ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change 1<t at ht
    simp only [f,partialFunction,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_intCast,
      Complex.ofReal_cpow (by linarith : 0≤t),Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_one]
  rw [eq,integral_complex_ofReal,←Complex.ofReal_mul,Complex.ofReal_im]

private theorem partial_small (d : ℕ) {x : ℝ} (xp : 1≤x) : ‖partialFunction d x‖≤x := by
  calc ‖partialFunction d x‖ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, ‖(quadraticValue d n:ℂ)‖ := norm_sum_le _ _
       _ ≤ ∑ _n ∈ Icc 1 ⌊x⌋₊, (1:ℝ) := Finset.sum_le_sum (fun i _ => by
         rcases quadraticValue_trichotomy d i with h|h|h <;> simp [h])
       _ ≤ x := by simpa using Nat.floor_le (zero_le_one.trans xp)

/-- The partial sum bounded by both x and q yields a subpower upper
bound at one, by interpolating before integration. -/
theorem Lχ_one_upper {d q : ℕ} (dp : 0<d) (qp : 0<q) (neg : ∃ n, quadraticValue d n= -1)
    (can : ∀ n, |∑ i ∈ Icc 1 n, quadraticArithmetic d i|≤(q:ℤ))
    {ε : ℝ} (ep : 0<ε) (eu : ε≤1) : ‖Lχ d 1‖≤(q:ℝ)^ε/ε := by
  rw [Lχ_integral dp neg can (by norm_num : 0<(1:ℂ).re),one_mul]
  have exp : -1-ε < -1 := by linarith
  have dom := (integrableOn_Ioi_rpow_of_lt exp (by norm_num : (0:ℝ)<1)).const_mul ((q:ℝ)^ε)
  have b := norm_integral_le_of_norm_le dom (f := fun t : ℝ => partialFunction d t*(t:ℂ)^(-((1:ℂ)+1))) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have xx : 1<x := hx
    have xp : 0<x := by linarith
    have qpos : (0:ℝ)<q := by exact_mod_cast qp
    have h : ‖partialFunction d x‖≤q^ε*x^(1-ε) := by
      by_cases xq : x≤q
      · apply (partial_small d xx.le).trans
        calc x = x^ε*x^(1-ε) := by rw [←Real.rpow_add xp]; ring_nf; simp
             _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow xp.le xq ep.le) (by positivity)
      · have bound : ‖partialFunction d x‖≤(q:ℝ) := by
          have e : partialFunction d x=((∑ i ∈ Icc 1 ⌊x⌋₊, quadraticArithmetic d i:ℤ):ℂ) := by simp [partialFunction,quadraticArithmetic]
          rw [e,Complex.norm_intCast]; exact_mod_cast can ⌊x⌋₊
        apply bound.trans
        calc (q:ℝ) = (q:ℝ)^ε*(q:ℝ)^(1-ε) := by rw [←Real.rpow_add qpos]; ring_nf; simp
             _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow qpos.le (le_of_not_ge xq) (sub_nonneg.mpr eu)) (by positivity)
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos xp]
    calc _ ≤ ((q:ℝ)^ε*x^(1-ε))*x^(-((1:ℂ)+1)).re := mul_le_mul_of_nonneg_right h (by positivity)
         _ = _ := by rw [mul_assoc,←Real.rpow_add xp]; congr 2; simp; ring)
  rw [integral_const_mul,integral_Ioi_rpow_of_lt exp (by norm_num)] at b
  apply b.trans_eq
  rw [Real.one_rpow,show -1-ε+1= -ε by ring]
  ring

#print axioms Lχ_one_upper
end Erdos1148
