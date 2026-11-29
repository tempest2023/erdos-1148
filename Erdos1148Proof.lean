import Erdos1148Pole

namespace Erdos1148
open ArithmeticFunction Complex Metric Set Finset

abbrev relevant (d : ℕ) : Prop := SquarefreeNat d ∧ (d%4=2 ∨ d%4=3)

private structure CharData (d : ℕ) : Prop where
  pos : 0<d
  neg : ∃ n, quadraticValue d n= -1
  bound : ∀ n, |∑ i ∈ Finset.Icc 1 n, quadraticArithmetic d i|≤((4*d:ℕ):ℤ)

private theorem good_data {d : ℕ} (h : relevant d) : CharData d :=
  ⟨by rcases h.2 with h|h <;> omega,quadraticValue_nonprincipal h.2,quadratic_partial_sum_bound h.2⟩

private theorem pair_data {d e : ℕ} (hd : relevant d) (he : relevant e) (large : 2*e<d) : CharData (d*e) := by
  have ep := (good_data he).pos
  refine ⟨Nat.mul_pos (good_data hd).pos ep,product_character_nonprincipal hd.1 ep large,fun n => ?_⟩
  simpa only [quadraticArithmetic,ArithmeticFunction.coe_mk,quadraticValue_mul_top] using product_character_partial_sum_bound hd.1 ep large n

private theorem CharData.cap {d : ℕ} (h : CharData d) {z : ℂ} (a : 1/2≤z.re) (b : ‖z‖≤4) :
    ‖Lχ d z‖≤32*(d:ℝ) := by
  have r := Lχ_disk_bound h.pos h.neg h.bound z a b
  push_cast at r
  linarith

private theorem CharData.one {d : ℕ} (h : CharData d) : Lχ d 1=(quadraticLAtOne d:ℂ) :=
  Lχ_one h.pos h.neg h.bound

private theorem CharData.hol {d : ℕ} (h : CharData d) : Differentiable ℂ (Lχ d) := char_analytic h.pos h.neg

private theorem CharData.real {d : ℕ} (h : CharData d) {s : ℝ} (sp : 0<s) : (Lχ d s).im=0 :=
  Lχ_real h.pos h.neg h.bound sp

private theorem real_coefficients {f : ArithmeticFunction ℤ} (nn : ∀ n, 0≤f n) :
    ∀ n, 0≤(asComplex f n).re ∧ (asComplex f n).im=0 := by
  intro n; simp [asComplex,nn]

private theorem two_nonnegative {d : ℕ} (h : relevant d) (n : ℕ) :
    0≤((zeta:ArithmeticFunction ℤ)*quadraticArithmetic d) n := by
  rw [←square_zeta_squarefree, mul_assoc,←root_eq_squarefree_convolution h.1 h.2,mul_apply]
  apply Finset.sum_nonneg
  intro ab _
  have b : 0≤rootArithmetic d ab.2 := Int.natCast_nonneg _
  apply mul_nonneg _ b
  simp only [onSquares,ArithmeticFunction.coe_mk]
  split <;> simp
  split <;> decide

private theorem normalizer_eq {z : ℂ} (gt : 1<z.re) : poleZeta z=(z-1)*riemannZeta z := by
  exact Function.update_of_ne (by rintro rfl; exact lt_irrefl _ gt) _ _

private theorem disk_bounds {C Z : ℝ} (Z1 : 1≤Z) (Zb : ∀ z ∈ sphere (2:ℂ) (3/2), ‖poleZeta z‖≤Z)
    (P : ℂ → ℂ) (b : ∀ z : ℂ, 1/2≤z.re → ‖z‖≤4 → ‖poleZeta z‖≤Z → ‖P z‖≤C) :
    ‖P 1‖≤C ∧ ∀ z ∈ sphere (2:ℂ) (3/2), ‖P z‖≤C :=
  ⟨b 1 (by norm_num) (by norm_num) (by simpa using Z1),fun z hz =>
    b z (pole_sphere_geometry hz).1 (pole_sphere_geometry hz).2.1 (Zb z hz)⟩

private theorem single_family : ∃ D : ℕ, ∀ d : ℕ, D≤d → relevant d → ∀ t : ℝ,
    1<t → t≤9/8 → t^(32*131072:ℕ)≤2 → 0<(poleZeta (2-(t:ℂ))).re →
    0≤(Lχ d (2-(t:ℂ))).re → (t-1)/2≤quadraticLAtOne d*(d:ℝ)^siegelExponent := by
  obtain ⟨Z,Z1,Zb⟩ := poleZeta_bound
  obtain ⟨D,est⟩ := subpower_residue (C := Z*32) (by linarith)
  refine ⟨D,fun d hd h t t1 tu pow zsign lsign => ?_⟩
  have data := good_data h
  have : NeZero (4*d) := ⟨Nat.mul_ne_zero (by decide) data.pos.ne'⟩
  let P := fun z => poleZeta z*Lχ d z
  let f := (zeta:ArithmeticFunction ℤ)*quadraticArithmetic d
  have b := disk_bounds Z1 Zb P (C := Z*32*(d:ℝ)^2) (by
    intro z re size zb
    have cap := mul_le_mul zb (data.cap re size) (norm_nonneg _) (by linarith)
    rw [show ‖P z‖=‖poleZeta z‖*‖Lχ d z‖ by exact norm_mul ..]
    apply cap.trans
    have one : (1:ℝ)≤d := by exact_mod_cast data.pos
    nlinarith [mul_nonneg (by linarith : 0≤Z) (show 0≤(d:ℝ)^2-d by nlinarith [mul_nonneg (show 0≤(d:ℝ)-1 by linarith) (Nat.cast_nonneg d)])])
  have mult : f.IsMultiplicative := isMultiplicative_zeta.natCast.mul
    ⟨quadraticValue_one d,fun {_ _} _ => quadraticValue_mul d _ _⟩
  have S (s : ℂ) (hs : 1<s.re) := absolute_product (zeta_summable hs) (char_summable d hs)
  apply est d hd P _ t (asComplex f) (poleZeta_hol.mul data.hol) (by simp [P,data.one]) b.1 b.2
    (real_coefficients (two_nonnegative h)) (by simp [asComplex,mult.1]) (fun s hs => (S s hs).1) ?_ t1 tu pow ?_
  · intro s hs; simp only [P,f,(S s hs).2,zeta_series hs,←Lχ_series d hs,normalizer_eq hs,mul_assoc]
  · have real := data.real (s := 2-t) (by linarith)
    push_cast at real
    simp only [P,Complex.mul_re,real,mul_zero,sub_zero]
    exact mul_nonneg zsign.le lsign

private theorem pair_family {e : ℕ} (he : relevant e) : ∃ D : ℕ, ∀ d : ℕ, D≤d → relevant d → 2*e<d →
    ∀ t : ℝ, 1<t → t≤9/8 → t^(32*131072:ℕ)≤2 → Lχ e (2-(t:ℂ))=0 →
    (t-1)/2≤(quadraticLAtOne d*quadraticLAtOne e*quadraticLAtOne (d*e))*(d:ℝ)^siegelExponent := by
  obtain ⟨Z,Z1,Zb⟩ := poleZeta_bound
  let C := Z*32^3*(e:ℝ)^2
  have ed := good_data he
  have ep : (0:ℝ)<e := by exact_mod_cast ed.pos
  obtain ⟨D,est⟩ := subpower_residue (C := C) (by dsimp [C]; positivity)
  refine ⟨D,fun d hd h large t t1 tu pow zero => ?_⟩
  have dd := good_data h
  have pd := pair_data h he large
  have : NeZero (4*d) := ⟨Nat.mul_ne_zero (by decide) dd.pos.ne'⟩
  have : NeZero (4*e) := ⟨Nat.mul_ne_zero (by decide) ed.pos.ne'⟩
  have : NeZero (4*(d*e)) := ⟨Nat.mul_ne_zero (by decide) pd.pos.ne'⟩
  let P := fun z => poleZeta z*Lχ d z*Lχ e z*Lχ (d*e) z
  have b := disk_bounds Z1 Zb P (C := C*(d:ℝ)^2) (by
    intro z re size zb
    have zpos : 0≤Z := by linarith
    have s1 := mul_le_mul zb (dd.cap re size) (norm_nonneg _) zpos
    have s2 := mul_le_mul s1 (ed.cap re size) (norm_nonneg _) (by positivity)
    have s3 := mul_le_mul s2 (pd.cap re size) (norm_nonneg _) (by positivity)
    simp only [P,norm_mul]
    apply s3.trans_eq
    dsimp [C]; push_cast; ring)
  have S (s : ℂ) (hs : 1<s.re) := absolute_product (zeta_summable hs) (char_summable d hs)
  have U (s : ℂ) (hs : 1<s.re) := absolute_product (S s hs).1 (char_summable e hs)
  have V (s : ℂ) (hs : 1<s.re) := absolute_product (U s hs).1 (char_summable (d*e) hs)
  apply est d hd P _ t (asComplex (fourCoefficients d e))
    (((poleZeta_hol.mul dd.hol).mul ed.hol).mul pd.hol) (by simp [P,dd.one,ed.one,pd.one])
    b.1 b.2 (real_coefficients (four_coefficients_nonneg d e)) (by simp [asComplex,four_coefficients_one])
    (fun s hs => (V s hs).1) ?_ t1 tu pow (by simp [P,zero])
  intro s hs
  simp only [P,fourCoefficients,(V s hs).2,(U s hs).2,(S s hs).2,zeta_series hs,←Lχ_series _ hs,normalizer_eq hs]
  ring

#print axioms single_family
#print axioms pair_family
private theorem exponent_double {d : ℕ} (dp : 0<d) :
    (d:ℝ)^(1/(65536:ℝ))=(d:ℝ)^siegelExponent*(d:ℝ)^siegelExponent := by
  rw [←Real.rpow_add (by exact_mod_cast dp)]
  norm_num [siegelExponent]

/-- A single constant and threshold for the entire squarefree family. The choice
of a possible exceptional character is made before quantifying over d. -/
theorem uniform_quadratic_lower : uniformQuadraticLower := by
  obtain ⟨T,T1,Tu,interval⟩ := common_pole_interval
  by_cases exceptional : ∃ (e : ℕ) (t : ℝ), relevant e ∧ 1<t ∧ t≤T ∧ Lχ e (2-(t:ℂ))=0
  · obtain ⟨e,t,he,t1,tt,zero⟩ := exceptional
    have ep := (good_data he).pos
    have lepos := quadraticLAtOne_pos he.1 he.2
    have εp : 0<siegelExponent := by norm_num [siegelExponent]
    let B := ((4:ℝ)*e)^siegelExponent/siegelExponent
    have er : (0:ℝ)<e := by exact_mod_cast ep
    have bp : 0<B := by dsimp [B]; positivity
    obtain ⟨D,hd⟩ := pair_family he
    refine ⟨((t-1)/2)/(quadraticLAtOne e*B),by positivity,max D (2*e+1),fun d large sf fund => ?_⟩
    have dl : 2*e<d := by have := le_trans (le_max_right ..) large; omega
    have hd' : relevant d := ⟨sf,fund⟩
    have data := pair_data hd' he dl
    have H := hd d (le_trans (le_max_left ..) large) hd' dl t t1 (tt.trans Tu) (interval t t1.le tt).1 zero
    let v := (d:ℝ)^siegelExponent
    have vp : 0≤v := by positivity
    have upper := Lχ_one_upper data.pos (Nat.mul_pos (by decide) data.pos) data.neg data.bound εp (by norm_num [siegelExponent])
    rw [data.one,Complex.norm_real,Real.norm_eq_abs] at upper
    have fact : ((4*(d*e):ℕ):ℝ)^siegelExponent/siegelExponent=B*v := by
      rw [show ((4*(d*e):ℕ):ℝ)=(4*(e:ℝ))*(d:ℝ) by push_cast; ring,Real.mul_rpow (by positivity) (by positivity)]
      dsimp [B,v]; ring
    rw [fact] at upper
    have lde := (le_abs_self (quadraticLAtOne (d*e))).trans upper
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lde
      (mul_nonneg (quadraticLAtOne_nonneg sf fund) lepos.le)) vp
    rw [div_le_iff₀ (mul_pos lepos bp),exponent_double (by omega)]
    exact (H.trans hmul).trans_eq (by dsimp [v]; ring)
  · obtain ⟨D,hd⟩ := single_family
    refine ⟨(T-1)/2,by linarith,D,fun d large sf fund => ?_⟩
    have hd' : relevant d := ⟨sf,fund⟩
    have data := good_data hd'
    let F := fun t : ℝ => (Lχ d (2-(t:ℂ))).re
    have cont : Continuous F := continuous_re.comp (data.hol.continuous.comp (continuous_const.sub continuous_ofReal))
    have val : 0<F 1 := by
      change 0<(Lχ d (2-1)).re
      rw [show (2:ℂ)-1=1 by norm_num,data.one,Complex.ofReal_re]
      exact quadraticLAtOne_pos sf fund
    have sign : 0≤F T := by
      by_contra! fail
      obtain ⟨t,ht,z⟩ := intermediate_value_Icc' T1.le cont.continuousOn (show (0:ℝ) ∈ Set.Icc (F T) (F 1) from ⟨fail.le,val.le⟩)
      have strict : 1<t := lt_of_le_of_ne ht.1 (fun eq => by subst t; linarith)
      apply exceptional
      refine ⟨d,t,hd',strict,ht.2,Complex.ext z ?_⟩
      have r := data.real (s := 2-t) (by linarith [ht.2])
      push_cast at r
      exact r
    have H := hd d large hd' T T1 Tu (interval T T1.le le_rfl).1 (interval T T1.le le_rfl).2 sign
    have d1 : (1:ℝ)≤d := by exact_mod_cast data.pos
    have v1 := Real.one_le_rpow d1 (by norm_num [siegelExponent] : 0≤siegelExponent)
    rw [exponent_double data.pos]
    apply H.trans
    apply mul_le_mul_of_nonneg_left _ (quadraticLAtOne_nonneg sf fund)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left v1 (le_trans zero_le_one v1)

theorem arbitrary_scale_density : ArbitraryScaleDensity := density_of_quadratic_lower uniform_quadratic_lower

/-- Every sufficiently large integer has a bounded representation. -/
theorem erdos1148 : Statement := statement_of_arbitrary_scale_density arbitrary_scale_density

#print Represented
#print Statement
#check erdos1148
#check (erdos1148 : ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∃ x y z : ℤ,
  n = x^2+y^2-z^2 ∧ max (max (x^2) (y^2)) (z^2) ≤ n)
#print axioms arbitrary_scale_density
#print axioms uniform_quadratic_lower
#print axioms erdos1148
end Erdos1148
