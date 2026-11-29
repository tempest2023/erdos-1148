import Erdos1148Density

namespace Erdos1148
open Finset ArithmeticFunction

private theorem squarefree_mathlib {d : ℕ} (sf : SquarefreeNat d) (dp : d≠0) : Squarefree d := by
  intro a div
  obtain ⟨b,eq⟩ := div
  have h := sf a b (by simpa [sq] using eq)
  apply Nat.isUnit_iff.mpr
  by_cases z : a=0
  · simp [z] at eq; contradiction
  · omega

private theorem new_odd_prime {d e : ℕ} (sf : SquarefreeNat d) (ep : 0<e) (large : 2*e<d) :
    ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ ¬p ∣ 2*e := by
  have dp : d≠0 := by omega
  have nz : 2*e≠0 := by omega
  have no : ¬d ∣ 2*e := fun h => (Nat.le_of_dvd (by omega) h).not_gt large
  rw [←Nat.factorization_le_iff_dvd dp nz] at no
  obtain ⟨p,fail⟩ := Classical.not_forall.mp no
  have pp : p.Prime := by by_contra bad; rw [Nat.factorization_eq_zero_of_not_prime d bad] at fail; omega
  have u := (squarefree_mathlib sf dp).natFactorization_le_one p
  refine ⟨p,pp,(pp.dvd_iff_one_le_factorization dp).mpr (by omega),?_⟩
  exact fun div => by have h := pp.factorization_pos_of_dvd nz div; omega

theorem quadraticValue_mul_top (d e n : ℕ) :
    quadraticValue (d*e) n=quadraticValue d n*quadraticValue e n := by
  by_cases ev : n%2=0 <;> simp [quadraticValue,ev,jacobiSym.mul_left]

/-- Outside the finite interval d ≤ 2e, the product character has an
explicitly prescribed negative residue class, for every fixed e > 0. -/
theorem product_character_nonprincipal {d e : ℕ} (sf : SquarefreeNat d) (ep : 0<e) (large : 2*e<d) :
    ∃ n : ℕ, quadraticValue (d*e) n= -1 := by
  obtain ⟨p,hp,⟨u,du⟩,fresh⟩ := new_odd_prime sf ep large
  have pn2 : p≠2 := by intro h; subst p; exact fresh (dvd_mul_right 2 e)
  have hodd := hp.odd_of_ne_two pn2
  have up : u≠0 := by intro z; simp [z] at du; omega
  have pu : ¬p ∣ u := by
    rintro ⟨v,eq⟩
    have bad := sf p v (by rw [du,eq]; ring)
    exact hp.one_lt.not_ge bad
  have pe : ¬p ∣ e := fun l => fresh (dvd_mul_of_dvd_right l _)
  obtain ⟨j,m,mo,part⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero up ep.ne') 2 (by decide)
  have pm : ¬p ∣ m := fun div => (hp.not_dvd_mul pu pe) (part ▸ dvd_mul_of_dvd_right div _)
  have co : p.Coprime (8*m) := Nat.coprime_mul_iff_right.mpr ⟨
      (Nat.coprime_two_right.mpr hodd).pow_right 3,hp.coprime_iff_not_dvd.mpr pm⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ns⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  let crt := Nat.chineseRemainder co a.val 1
  let n := crt.val
  have cm : n ≡ 1 [MOD m] := Nat.ModEq.of_dvd (dvd_mul_left m 8) crt.property.2
  have c8 : n%8=1 := Nat.ModEq.of_dvd (dvd_mul_right 8 m) crt.property.2
  have n4 : n%4=1 := by omega
  have no : n%2=1 := by omega
  have one : jacobiSym (n:ℤ) m=1 := by
    rw [jacobiSym.mod_left n m,←jacobiSym.one_left m,jacobiSym.mod_left 1 m]
    congr 1
    exact Int.natCast_modEq_iff.mpr cm
  have neg : jacobiSym (n:ℤ) p= -1 := by
    rw [←jacobiSym.legendreSym.to_jacobiSym]
    apply (legendreSym.eq_neg_one_iff _).mpr
    simpa [show (n:ZMod p)=a from ((ZMod.natCast_eq_natCast_iff ..).mpr crt.property.1).trans (ZMod.natCast_zmod_val a)] using ns
  have eq : d*e=2^j*(p*m) := by rw [du,Nat.mul_assoc,part]; ring
  refine ⟨n,?_⟩
  simp only [quadraticValue,no,one_ne_zero,if_false,eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.at_two (Nat.odd_iff.mpr no),
    ZMod.χ₈_nat_eq_if_mod_eight,jacobiSym.mul_left,
    jacobiSym.quadratic_reciprocity_one_mod_four' hodd n4,
    jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) n4,neg,one]
  simp [c8,no]

theorem product_character_partial_sum_bound {d e : ℕ} (sf : SquarefreeNat d)
    (ep : 0<e) (large : 2*e<d) (N : ℕ) :
    |∑ i ∈ Icc 1 N, quadraticValue d i * quadraticValue e i|≤(4*(d*e):ℕ) := by
  simp_rw [←quadraticValue_mul_top]
  obtain ⟨n,neg⟩ := product_character_nonprincipal sf ep large
  have pos := Nat.mul_pos (by omega : 0<d) ep
  have zero := complete_period_cancel (by omega : 1<4*(d*e)) _ (quadraticValue_mod _) (quadraticValue_mul _)
    ⟨n,quadraticValue_coprime (by rw [neg]; decide),neg⟩
  have unit (i : ℕ) : |quadraticValue (d*e) i|≤1 := by
    rcases quadraticValue_trichotomy (d*e) i with h|h|h <;> simp [h]
  have b := bounded_periodic_prefix (by omega : 0<4*(d*e)) _ (quadraticValue_mod _) unit zero (N+1)
  rwa [sum_range_succ',show quadraticValue (d*e) 0=0 by simp [quadraticValue],add_zero,←prefix_as_range] at b

#print axioms product_character_partial_sum_bound

private def primeKernel (a b : ℤ) (j : ℕ) := ∑ i ∈ range (j+1), a^i*b^(j-i)

private theorem kernel_nonnegative {a b : ℤ} (ap : 0≤a) (bp : 0≤b) (j : ℕ) :
    0≤primeKernel a b j := Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg ap _) (pow_nonneg bp _)

private theorem opposite_kernel (b : ℤ) (j : ℕ) : 0≤primeKernel (-b) b j := by
  have eq : primeKernel (-b) b j=b^j*∑ i ∈ range (j+1), (-1:ℤ)^i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have le : i≤j := by have := Finset.mem_range.mp hi; omega
    rw [neg_eq_neg_one_mul b,mul_pow,mul_assoc,←pow_add,Nat.add_sub_of_le le,mul_comm]
  rw [eq,neg_one_geom_sum]
  split
  · simp
  · rename_i no
    have ev : Even j := by rw [Nat.even_iff] at *; omega
    simpa using ev.pow_nonneg b

private theorem convolution_at_power (f g : ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (f*g) (p^j) = ∑ i ∈ range (j+1), f (p^i)*g (p^(j-i)) := by
  rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => f a*g b),Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.pow_div (by have := Finset.mem_range.mp hi; omega) hp.pos]

private theorem convolution_kernel (f g : ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime)
    (a b : ℤ) (hf : ∀ i : ℕ, f (p^i)=a^i) (hg : ∀ i : ℕ, g (p^i)=b^i) (j : ℕ) :
    (f*g) (p^j)=primeKernel a b j := by simp only [convolution_at_power f g hp j,hf,hg,primeKernel]

/-- Coefficients of the product of the four Dirichlet series in the
exceptional-character argument, including ramified primes. -/
noncomputable def fourCoefficients (d e : ℕ) : ArithmeticFunction ℤ :=
  (zeta : ArithmeticFunction ℤ) * quadraticArithmetic d * quadraticArithmetic e * quadraticArithmetic (d*e)

private theorem quad_mult (d : ℕ) : (quadraticArithmetic d).IsMultiplicative :=
  ⟨quadraticValue_one d,fun {_ _} _ => quadraticValue_mul d _ _⟩

theorem four_coefficients_nonneg (d e n : ℕ) : 0≤fourCoefficients d e n := by
  have mult : (fourCoefficients d e).IsMultiplicative :=
    (((isMultiplicative_zeta.natCast.mul (quad_mult d)).mul (quad_mult e)).mul (quad_mult _))
  by_cases nz : n=0
  · simp [nz]
  rw [mult.multiplicative_factorization _ nz]
  apply Finset.prod_nonneg
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  let a := quadraticValue d p
  let b := quadraticValue e p
  let z : ArithmeticFunction ℤ := zeta
  let f := quadraticArithmetic d
  let g := quadraticArithmetic e
  let t := quadraticArithmetic (d*e)
  have hz (i : ℕ) : z (p^i)=(1:ℤ)^i := by simp [z,zeta_apply_ne (pow_ne_zero _ pp.ne_zero)]
  have hf (i : ℕ) : f (p^i)=a^i := quadraticValue_pow d p i
  have hg (i : ℕ) : g (p^i)=b^i := quadraticValue_pow e p i
  have ht (i : ℕ) : t (p^i)=(a*b)^i := (quadraticValue_pow _ _ _).trans (congrArg (·^i) (quadraticValue_mul_top d e p))
  have pair (u v : ArithmeticFunction ℤ) (j : ℕ) (hu : ∀ i, 0≤u (p^i)) (hv : ∀ i, 0≤v (p^i)) :
      0≤(u*v) (p^j) := by rw [convolution_at_power u v pp]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (hv _)
  change 0≤(z*f*g*t) (p^_)
  by_cases an : a= -1
  · rw [show z*f*g*t=(f*z)*(t*g) by ring]
    refine pair _ _ _ ?_ ?_
    · intro i; rw [convolution_kernel f z pp _ _ hf hz,an]; exact opposite_kernel 1 i
    · intro i; rw [convolution_kernel t g pp _ _ ht hg,an,neg_one_mul]; exact opposite_kernel b i
  by_cases bn : b= -1
  · rw [show z*f*g*t=(g*z)*(t*f) by ring]
    refine pair _ _ _ ?_ ?_
    · intro i; rw [convolution_kernel g z pp _ _ hg hz,bn]; exact opposite_kernel 1 i
    · intro i; rw [convolution_kernel t f pp _ _ ht hf,bn,mul_neg_one]; exact opposite_kernel a i
  have ap : 0≤a := by rcases quadraticValue_trichotomy d p with h|h|h <;> change _ at an <;> dsimp [a] at * <;> omega
  have bp : 0≤b := by rcases quadraticValue_trichotomy e p with h|h|h <;> dsimp [b] at * <;> omega
  rw [show z*f*g*t=(z*f)*(t*g) by ring]
  exact pair _ _ _ (fun i => (convolution_kernel z f pp _ _ hz hf i).symm ▸ kernel_nonnegative (by decide) ap i)
    (fun i => (convolution_kernel t g pp _ _ ht hg i).symm ▸ kernel_nonnegative (mul_nonneg ap bp) bp i)

theorem four_coefficients_one (d e : ℕ) : fourCoefficients d e 1=1 := by
  exact (((isMultiplicative_zeta.natCast.mul (quad_mult d)).mul (quad_mult e)).mul (quad_mult _)).1

#print axioms four_coefficients_nonneg
end Erdos1148
