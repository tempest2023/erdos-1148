import Erdos1148Mean
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Erdos1148
open Finset ArithmeticFunction

/-- The real quadratic character of discriminant 4d, on natural arguments. -/
noncomputable def quadraticValue (d n : ℕ) : ℤ :=
  if n % 2 = 0 then 0 else jacobiSym d n

@[simp] theorem quadraticValue_one (d : ℕ) : quadraticValue d 1 = 1 := by
  simp [quadraticValue]

theorem quadraticValue_mod (d n : ℕ) : quadraticValue d n = quadraticValue d (n % (4*d)) := by
  have parity : n % (4*d) % 2 = n % 2 := Nat.mod_mod_of_dvd _ ⟨2*d,by omega⟩
  simp only [quadraticValue,parity]
  split
  · rfl
  · exact jacobiSym.mod_right' d (Nat.odd_iff.mpr (by omega))

theorem quadraticValue_mul (d m n : ℕ) :
    quadraticValue d (m*n) = quadraticValue d m * quadraticValue d n := by
  by_cases hm : m%2=0
  · simp [quadraticValue,Nat.mul_mod,hm]
  by_cases hn : n%2=0
  · simp [quadraticValue,Nat.mul_mod,hn]
  have m1 : m%2=1 := by omega
  have n1 : n%2=1 := by omega
  have both : m*n%2=1 := by rw [Nat.mul_mod,m1,n1]
  simpa [quadraticValue,both,hm,hn] using
    jacobiSym.mul_right' (d:ℤ) (by omega : m≠0) (by omega : n≠0)

theorem quadraticValue_pow (d p j : ℕ) : quadraticValue d (p^j)=(quadraticValue d p)^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,pow_succ,quadraticValue_mul,ih]

theorem quadraticValue_trichotomy (d n : ℕ) :
    quadraticValue d n=0 ∨ quadraticValue d n=1 ∨ quadraticValue d n= -1 := by
  unfold quadraticValue
  split
  · exact Or.inl rfl
  · exact jacobiSym.trichotomy _ _

private theorem quadraticValue_congr_top {a b : ℤ} {n : ℕ} (h : (n:ℤ) ∣ a-b) :
    jacobiSym a n=jacobiSym b n := by
  rw [jacobiSym.mod_left a n,jacobiSym.mod_left b n]
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)]

/-- A negative value in each of the two remaining discriminant classes. -/
theorem quadraticValue_nonprincipal {d : ℕ} (fund : d%4=2 ∨ d%4=3) :
    ∃ n : ℕ, quadraticValue d n= -1 := by
  rcases fund with even|odd
  · let m := d/2
    have dm : d=2*m := by dsimp [m]; omega
    let n := 4*m+1
    have mo : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
    have no : n%2=1 := by dsimp [n]; omega
    have n4 : n%4=1 := by dsimp [n]; omega
    have n8 : n%8=5 := by dsimp [n,m]; omega
    have one : jacobiSym (n:ℤ) m=1 := by
      rw [quadraticValue_congr_top (b := 1) ⟨4,by dsimp [n]; ring⟩,jacobiSym.one_left]
    refine ⟨n,?_⟩
    simp only [quadraticValue,no,one_ne_zero,if_false,dm,Nat.cast_mul,Nat.cast_ofNat]
    rw [jacobiSym.mul_left,jacobiSym.quadratic_reciprocity_one_mod_four' mo n4,one,
      jacobiSym.at_two (Nat.odd_iff.mpr no),ZMod.χ₈_nat_eq_if_mod_eight]
    simp [no,n8]
  · let n := 2*d-1
    have do' : Odd d := Nat.odd_iff.mpr (by omega)
    have no : n%2=1 := by dsimp [n]; omega
    have n4 : n%4=1 := by dsimp [n]; omega
    have neg : jacobiSym (n:ℤ) d=jacobiSym (-1) d := by
      apply quadraticValue_congr_top
      refine ⟨2,?_⟩
      dsimp [n]; omega
    refine ⟨n,?_⟩
    simp only [quadraticValue,no,one_ne_zero,if_false]
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' do' n4,neg,
      jacobiSym.at_neg_one do',ZMod.χ₄_nat_eq_if_mod_four]
    simp [show d%2=1 by omega,odd]

private theorem prime_in_integral_form {p : ℕ} (hp : p.Prime) : Prime (p:ℤ) := by
  refine ⟨by exact_mod_cast hp.one_lt,?_⟩
  rintro ⟨a,b,ha,hb,eq⟩
  have e : p=a.toNat*b.toNat := by
    simpa [Int.toNat_mul (by omega : 0≤a) (by omega : 0≤b)] using congrArg Int.toNat eq
  have div : a.toNat ∣ p := ⟨b.toNat,e⟩
  rcases (Nat.dvd_prime hp).mp div with one|full
  · omega
  · have lt := Nat.mul_lt_mul_of_pos_left (by omega : 1<b.toNat) (by omega : 0<a.toNat)
    omega

theorem quadraticValue_at_prime (d p : ℕ) (hp : p.Prime) :
    quadraticValue d p = splittingSign d p := by
  classical
  by_cases two : p=2
  · simp [two,quadraticValue,splittingSign]
  have odd : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two two)
  have two' : (p:ℤ)≠2 := by exact_mod_cast two
  have : Fact p.Prime := ⟨hp⟩
  simp only [quadraticValue,odd,one_ne_zero,if_false,←jacobiSym.legendreSym.to_jacobiSym,splittingSign,two',false_or]
  by_cases ram : (p:ℤ) ∣ d
  · rw [if_pos ram]
    exact (legendreSym.eq_zero_iff _ _).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ram)
  rw [if_neg ram]
  have unit : ((d:ℤ) : ZMod p)≠0 := fun h => ram ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have iff : (∃ b : ℤ, (p:ℤ) ∣ (d:ℤ)-b^2) ↔ IsSquare ((d:ℤ) : ZMod p) := by
    constructor
    · rintro ⟨b,root⟩
      exact ⟨b,by simpa [sq] using ((ZMod.intCast_eq_intCast_iff_dvd_sub (b^2) d p).mpr root).symm⟩
    · rintro ⟨b,root⟩
      obtain ⟨v,rfl⟩ := ZMod.intCast_surjective b
      exact ⟨v,(ZMod.intCast_eq_intCast_iff_dvd_sub (v^2) d p).mp (by simpa [sq] using root.symm)⟩
  split
  · exact (legendreSym.eq_one_iff p unit).mpr (iff.mp ‹_›)
  · rename_i none
    exact (legendreSym.eq_neg_one_iff p).mpr (fun sqr => none (iff.mpr sqr))

noncomputable def quadraticArithmetic (d : ℕ) : ArithmeticFunction ℤ :=
  ⟨quadraticValue d,by simp [quadraticValue]⟩

private theorem quadratic_multiplicative (d : ℕ) : (quadraticArithmetic d).IsMultiplicative :=
  ⟨quadraticValue_one _,fun {m n} _ => quadraticValue_mul d m n⟩

private theorem root_multiplicative (d : ℕ) : (rootArithmetic d).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [rootArithmetic,localRoots,List.range_succ],?_⟩
  intro m n hm hn cop
  have h := localRoots_multiplicative d m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) cop
  change ((localRoots d ((m*n:ℕ):ℤ)).length:ℤ)=_
  simpa [rootArithmetic] using congrArg (fun i : ℕ => (i:ℤ)) h

/-- Exact coefficient identity at every modulus, with Dirichlet multiplication
and the pointwise square of the Möbius function. -/
theorem root_eq_squarefree_convolution {d : ℕ} (sf : SquarefreeNat d) (fund : d%4=2 ∨ d%4=3) :
    rootArithmetic d=moebius.ppow 2 * quadraticArithmetic d := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (root_multiplicative d) _
    ((isMultiplicative_moebius.ppow).mul (quadratic_multiplicative d))).mpr
  intro p j hp
  cases j with
  | zero => simp [(root_multiplicative d).1,(quadratic_multiplicative d).1]
  | succ j =>
    have loc := prime_power_root_coefficient sf fund p (prime_in_integral_form hp) j
    rw [←quadraticValue_at_prime d p hp] at loc
    change ((localRoots d ((p^(j+1):ℕ):ℤ)).length:ℤ)=_
    rw [Nat.cast_pow,loc,mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => moebius.ppow 2 a * quadraticArithmetic d b),Nat.sum_divisors_prime_pow hp]
    rw [Finset.sum_range_succ',Finset.sum_range_succ']
    have tail : ∀ i : ℕ, moebius.ppow 2 (p^(i+1+1))=0 := by
      intro i
      rw [ppow_apply (by decide),moebius_apply_prime_pow hp (by omega),if_neg (by omega),zero_pow (by decide)]
    simp only [tail,zero_mul,Finset.sum_const_zero,zero_add,pow_zero,Nat.div_one,pow_one,
      ppow_apply (by decide : 0<2),moebius_apply_prime hp,moebius_apply_one,neg_one_sq,one_pow,one_mul]
    have div : p^(j+1)/p=p^j := by rw [pow_succ,Nat.mul_div_cancel _ hp.pos]
    change _ = quadraticValue d (p^(j+1)/p) + quadraticValue d (p^(j+1))
    rw [div,quadraticValue_pow,quadraticValue_pow,pow_succ]
    ring

#print axioms quadraticValue_mod
#print axioms quadraticValue_nonprincipal
#print axioms quadraticValue_at_prime
#print axioms root_eq_squarefree_convolution
open Filter
open scoped Topology

theorem root_moebius_square_convolution {d : ℕ} (sf : SquarefreeNat d) (fund : d%4=2 ∨ d%4=3) :
    rootArithmetic d=onSquares moebius*(zeta : ArithmeticFunction ℤ)*quadraticArithmetic d := by
  rw [square_moebius_zeta,root_eq_squarefree_convolution sf fund]

theorem square_lift_character_sum {d : ℕ} (sf : SquarefreeNat d) (fund : d%4=2 ∨ d%4=3) (X : ℕ) :
    (squareLiftTotal d X:ℤ) = ∑ i ∈ Icc 1 X, (quadraticArithmetic d*(zeta : ArithmeticFunction ℤ)) i := by
  rw [←square_lift_summatory,root_eq_squarefree_convolution sf fund,←mul_assoc,square_zeta_squarefree,mul_comm]

private theorem quadratic_unit (d i : ℕ) : |quadraticValue d i|≤1 := by
  rcases quadraticValue_trichotomy d i with h|h|h <;> simp [h]

theorem quadraticValue_coprime {d n : ℕ} (nonzero : quadraticValue d n≠0) : n.Coprime (4*d) := by
  have odd : n%2≠0 := fun eq => nonzero (by simp [quadraticValue,eq])
  have jac : jacobiSym (d:ℤ) n≠0 := by simpa [quadraticValue,odd] using nonzero
  have h : Int.gcd (d:ℤ) n=1 := by
    by_contra bad
    exact jac (jacobiSym.eq_zero_iff.mpr ⟨by omega,bad⟩)
  apply Nat.coprime_mul_iff_right.mpr
  exact ⟨(Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right 2,
    Nat.Coprime.symm (by simpa [Nat.Coprime] using h)⟩

theorem quadratic_partial_sum_bound {d : ℕ} (fund : d%4=2 ∨ d%4=3) (N : ℕ) :
    |∑ i ∈ Icc 1 N, quadraticArithmetic d i| ≤ (4*d:ℕ) := by
  obtain ⟨n,neg⟩ := quadraticValue_nonprincipal fund
  have qp : 1<4*d := by omega
  have zero := complete_period_cancel qp (quadraticValue d) (quadraticValue_mod d) (quadraticValue_mul d)
    ⟨n,quadraticValue_coprime (by rw [neg]; decide),neg⟩
  have b := bounded_periodic_prefix (by omega : 0<4*d) _ (quadraticValue_mod d) (quadratic_unit d) zero (N+1)
  rwa [sum_range_succ',show quadraticValue d 0=0 by simp [quadraticValue],add_zero,←prefix_as_range] at b

/-- The ordered harmonic series, evaluated at one. -/
noncomputable def quadraticLAtOne (d : ℕ) : ℝ := limUnder atTop (harmonicPrefix (quadraticArithmetic d))

theorem quadratic_harmonic_tendsto {d : ℕ} (fund : d%4=2 ∨ d%4=3) :
    Tendsto (harmonicPrefix (quadraticArithmetic d)) atTop (𝓝 (quadraticLAtOne d)) := by
  obtain ⟨L,h⟩ := harmonicPrefix_has_limit _ (quadratic_partial_sum_bound fund)
  simpa only [quadraticLAtOne,h.limUnder_eq] using h

theorem square_lift_mean_tendsto {d : ℕ} (sf : SquarefreeNat d) (fund : d%4=2 ∨ d%4=3) :
    Tendsto (fun X : ℕ => (squareLiftTotal d X:ℝ)/X) atTop (𝓝 (quadraticLAtOne d)) := by
  apply (hyperbola_mean_tendsto _ (quadratic_unit d) (quadratic_partial_sum_bound fund)
    (quadratic_harmonic_tendsto fund)).congr
  intro X
  congr 1
  exact_mod_cast (square_lift_character_sum sf fund X).symm

theorem quadraticLAtOne_nonneg {d : ℕ} (sf : SquarefreeNat d) (fund : d%4=2 ∨ d%4=3) :
    0≤quadraticLAtOne d := le_of_tendsto_of_tendsto' tendsto_const_nhds
      (square_lift_mean_tendsto sf fund) (fun _ => by positivity)

/-- A uniform lower estimate in the single fixed exponent required here. -/
def uniformQuadraticLower : Prop := ∃ c : ℝ, 0<c ∧ ∃ D : ℕ, ∀ d : ℕ, D≤d →
  SquarefreeNat d → (d%4=2 ∨ d%4=3) → c ≤ quadraticLAtOne d * (d:ℝ)^(1/(65536:ℝ))

theorem density_of_quadratic_lower (uniform : uniformQuadraticLower) : ArbitraryScaleDensity := by
  obtain ⟨c,cp,D,lower⟩ := uniform
  let m : ℕ := 65536
  let K : ℕ := ⌈2/c+1⌉₊
  apply density_of_square_lift_means
  refine ⟨K^m,max D 1,fun d hd sf fund => ?_⟩
  have d1 : 1≤d := Nat.le_trans (Nat.le_max_right ..) hd
  have dr : (1:ℝ)≤d := by exact_mod_cast d1
  let t : ℝ := (d:ℝ)^(1/(m:ℝ))
  have t1 : 1≤t := Real.one_le_rpow dr (by positivity)
  have tm : t^m=(d:ℝ) := by
    dsimp [t]; rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)]
    have mp : (m:ℝ)≠0 := by dsimp [m]; norm_num
    rw [one_div,inv_mul_cancel₀ mp,Real.rpow_one]
  let b : ℕ := ⌈(2/c)*t⌉₊
  have cap : (b:ℝ)≤K*t := by
    have Kbig := Nat.le_ceil (2/c+1)
    calc (b:ℝ) ≤ (2/c)*t+1 := (Nat.ceil_lt_add_one (by positivity : 0≤(2/c)*t)).le
         _ ≤ (2/c+1)*t := by linarith
         _ ≤ K*t := mul_le_mul_of_nonneg_right Kbig (by linarith)
  have size := pow_le_pow_left₀ (Nat.cast_nonneg b) cap m
  rw [mul_pow,tm] at size
  refine ⟨b,by exact_mod_cast size,fun U => ?_⟩
  have l := lower d (Nat.le_trans (Nat.le_max_left ..) hd) sf fund
  change c≤quadraticLAtOne d*t at l
  have prod : 1<(b:ℝ)*quadraticLAtOne d := by
    have v := mul_le_mul_of_nonneg_right (Nat.le_ceil ((2/c)*t)) (quadraticLAtOne_nonneg sf fund)
    have w := mul_le_mul_of_nonneg_left l (by positivity : 0≤2/c)
    rw [div_mul_cancel₀ _ cp.ne'] at w
    linarith [mul_assoc (2/c) t (quadraticLAtOne d),mul_comm t (quadraticLAtOne d)]
  have ev := ((square_lift_mean_tendsto sf fund).const_mul (b:ℝ)).eventually (lt_mem_nhds prod)
  obtain ⟨X,ok,dx,xp⟩ := (ev.and ((eventually_ge_atTop U).and (eventually_ge_atTop 1))).exists
  refine ⟨X,dx,?_⟩
  change 1<(b:ℝ)*((squareLiftTotal d X:ℝ)/X) at ok
  rw [←mul_div_assoc,lt_div_iff₀ (by exact_mod_cast xp : (0:ℝ)<X),one_mul] at ok
  exact_mod_cast ok.le

theorem statement_of_quadratic_lower (uniform : uniformQuadraticLower) : Statement :=
  statement_of_arbitrary_scale_density (density_of_quadratic_lower uniform)

#print axioms density_of_quadratic_lower
#print axioms root_moebius_square_convolution
#print axioms square_lift_character_sum
#print axioms quadratic_partial_sum_bound
#print axioms quadratic_harmonic_tendsto
#print axioms square_lift_mean_tendsto
#print axioms statement_of_quadratic_lower
end Erdos1148
