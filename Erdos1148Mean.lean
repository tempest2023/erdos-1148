import Erdos1148
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos1148
open Finset ArithmeticFunction

/-- Extend an arithmetic function by zero away from positive squares. -/
def onSquares (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n.sqrt^2=n then f n.sqrt else 0,by simp⟩

private theorem onSquares_sq (f : ArithmeticFunction ℤ) (k : ℕ) : onSquares f (k^2)=f k := by
  simp [onSquares,Nat.sqrt_eq']

private theorem square_divisor_in_kernel {u v k : ℕ} (su : Squarefree u) (vp : v≠0)
    (kp : k≠0) : k^2 ∣ v^2*u ↔ k ∣ v := by
  constructor
  · intro h
    apply (Nat.factorization_le_iff_dvd kp vp).mp
    intro p
    have b := (Nat.factorization_le_iff_dvd (pow_ne_zero _ kp) (mul_ne_zero (pow_ne_zero _ vp) su.ne_zero)).mpr h p
    simp only [Nat.factorization_mul (pow_ne_zero _ vp) su.ne_zero,Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at b
    have := su.natFactorization_le_one p
    omega
  · exact fun h => dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) _

private theorem square_divisor_sum (f : ArithmeticFunction ℤ) {u v : ℕ}
    (sf : Squarefree u) (vp : v≠0) :
    ∑ a ∈ (v^2*u).divisors, onSquares f a = ∑ k ∈ v.divisors, f k := by
  classical
  have nz := mul_ne_zero (pow_ne_zero 2 vp) sf.ne_zero
  let S := (v^2*u).divisors.filter fun a => a.sqrt^2=a
  have fil : ∑ a ∈ (v^2*u).divisors, onSquares f a = ∑ a ∈ S, f a.sqrt := by
    simp [S,Finset.sum_filter,onSquares]
  rw [fil]
  apply Finset.sum_nbij' Nat.sqrt (·^2)
  · intro a ha
    obtain ⟨div,sq⟩ := Finset.mem_filter.mp ha
    have dv := Nat.dvd_of_mem_divisors div
    have ap := Nat.pos_of_mem_divisors div
    have kp : a.sqrt≠0 := by intro z; simp [z] at sq; omega
    exact Nat.mem_divisors.mpr ⟨(square_divisor_in_kernel sf vp kp).mp (by rw [sq]; exact dv),vp⟩
  · intro k hk
    have pos := Nat.pos_of_mem_divisors hk
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(square_divisor_in_kernel sf vp pos.ne').mpr
      (Nat.dvd_of_mem_divisors hk),nz⟩,by simp [Nat.sqrt_eq']⟩
  · exact fun _ ha => (Finset.mem_filter.mp ha).2
  · exact fun k _ => Nat.sqrt_eq' k
  · exact fun _ _ => rfl

theorem square_moebius_zeta : onSquares moebius * (zeta : ArithmeticFunction ℤ) = moebius.ppow 2 := by
  ext n
  by_cases nz : n=0
  · simp [nz]
  obtain ⟨u,v,_,vp,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero nz)
  subst n
  rw [coe_mul_zeta_apply,square_divisor_sum _ sf vp.ne',←coe_mul_zeta_apply,moebius_mul_coe_zeta,ppow_apply (by decide)]
  by_cases one : v=1
  · simp [one,moebius_sq_eq_one_of_squarefree sf]
  · have no : ¬Squarefree (v^2*u) := fun h =>
      one (Nat.isUnit_iff.mp (h v (by simp [sq])))
    simp [one_apply,one,moebius_eq_zero_of_not_squarefree no]

private theorem unique_square_part {u v k a : ℕ} (s : Squarefree u) (t : Squarefree a)
    (vp : v≠0) (kp : k≠0) (h : k^2*a=v^2*u) : k=v ∧ a=u := by
  have l : k ∣ v := (square_divisor_in_kernel s vp kp).mp (h ▸ dvd_mul_right (k^2) a)
  have r : v ∣ k := (square_divisor_in_kernel t kp vp).mp (h.symm ▸ dvd_mul_right (v^2) u)
  have eq := Nat.dvd_antisymm l r
  subst k
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.pos_of_ne_zero vp) _) h⟩

theorem square_zeta_squarefree :
    onSquares (zeta : ArithmeticFunction ℤ) * moebius.ppow 2 = (zeta : ArithmeticFunction ℤ) := by
  ext n
  by_cases zero : n=0
  · simp [zero]
  obtain ⟨u,v,_,vp,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero zero)
  rw [mul_apply,Finset.sum_eq_single (v^2,u)]
  · rw [onSquares_sq,ppow_apply (by decide),moebius_sq_eq_one_of_squarefree sf]
    simp [zeta_apply_ne vp.ne',zeta_apply_ne zero]
  · rintro ⟨a,b⟩ hab diff
    obtain ⟨prod,_⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    by_cases sq : a.sqrt^2=a
    · by_cases sb : Squarefree b
      · have ap : a.sqrt≠0 := by intro z; rw [z] at sq; simp at sq; simp [←sq] at prod; omega
        obtain ⟨e,f⟩ := unique_square_part sf sb vp.ne' ap (by rw [sq,prod,eq])
        exact (diff (Prod.ext (sq.symm.trans (congrArg (·^2) e)) f)).elim
      · simp [ppow_apply,moebius_eq_zero_of_not_squarefree sb]
    · simp [onSquares,sq]
  · exact fun nh => (nh (Nat.mem_divisorsAntidiagonal.mpr ⟨eq,zero⟩)).elim

/-- Finite hyperbola rearrangement, with both factors indexed by positive integers. -/
theorem summatory_convolution (f g : ArithmeticFunction ℤ) (X : ℕ) :
    ∑ n ∈ Icc 1 X, (f*g) n =
      ∑ a ∈ Icc 1 X, f a * ∑ b ∈ Icc 1 (X/a), g b := by
  classical
  simp only [mul_apply,Finset.mul_sum,Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨_,p⟩ => ⟨p.1,p.2⟩) (fun ⟨a,b⟩ => ⟨a*b,(a,b)⟩)
  · rintro ⟨n,a,b⟩ hx
    obtain ⟨hn,hp⟩ := Finset.mem_sigma.mp hx
    obtain ⟨eq,nz⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    obtain ⟨_,le⟩ := Finset.mem_Icc.mp hn
    change a*b=n at eq
    have ap : 0<a := by by_contra! h; simp_all
    have bp : 0<b := by by_contra! h; simp_all
    have ax : a≤X := le_trans (Nat.le_mul_of_pos_right a bp) (eq ▸ le)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨ap,ax⟩,Finset.mem_Icc.mpr
      ⟨bp,(Nat.le_div_iff_mul_le ap).mpr (by rw [Nat.mul_comm,eq]; exact le)⟩⟩
  · rintro ⟨a,b⟩ hx
    obtain ⟨ha,hb⟩ := Finset.mem_sigma.mp hx
    obtain ⟨ap,_⟩ := Finset.mem_Icc.mp ha
    obtain ⟨bp,lim⟩ := Finset.mem_Icc.mp hb
    have pos := Nat.mul_pos ap bp
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨pos,by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ap).mp lim⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,pos.ne'⟩⟩
  · rintro ⟨n,a,b⟩ hx
    have eq := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    change a*b=n at eq
    subst n; rfl
  · rintro ⟨a,b⟩ _; rfl
  · rintro ⟨n,a,b⟩ _; rfl

#print axioms square_moebius_zeta
#print axioms square_zeta_squarefree
#print axioms summatory_convolution

def rootArithmetic (d : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => ((localRoots d n).length:ℤ),by simp [localRoots]⟩

theorem sum_local_roots (d X : ℕ) :
    ∑ n ∈ Icc 1 X, rootArithmetic d n=((rootTable d X).length:ℤ) := by
  simp only [rootTable_length_sum]
  induction X with
  | zero => simp [rootArithmetic,localRoots,List.range_succ]
  | succ X ih =>
    rw [Finset.sum_Icc_succ_top (by omega),List.range_succ (n := X+1),List.map_append,List.sum_append]
    rw [ih]; simp [rootArithmetic]

private theorem square_supported_prefix (g : ℕ → ℤ) (X : ℕ) :
    ∑ a ∈ Icc 1 X, onSquares (zeta : ArithmeticFunction ℤ) a * g a =
      ∑ k ∈ Icc 1 X.sqrt, g (k^2) := by
  classical
  let S := (Icc 1 X).filter fun a => a.sqrt^2=a
  have fil : (∑ a ∈ Icc 1 X, onSquares (zeta : ArithmeticFunction ℤ) a*g a)=∑ a ∈ S, g a := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl
    intro a ha
    have ap := (Finset.mem_Icc.mp ha).1
    by_cases sq : a.sqrt^2=a
    · have kp : a.sqrt≠0 := by intro z; rw [z] at sq; simp at sq; omega
      simp [onSquares,sq,kp]
    · simp [onSquares,sq]
  rw [fil]
  apply Finset.sum_nbij' Nat.sqrt (·^2)
  · intro a ha
    obtain ⟨hs,eq⟩ := Finset.mem_filter.mp ha
    obtain ⟨ap,ax⟩ := Finset.mem_Icc.mp hs
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun z => by rw [z] at eq; simp at eq; omega),
      Nat.le_sqrt.mpr (by simpa [←sq,eq] using ax)⟩
  · intro k hk
    obtain ⟨kp,ks⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pow_pos kp,by simpa [sq] using Nat.le_sqrt.mp ks⟩,by rw [Nat.sqrt_eq']⟩
  · exact fun _ ha => (Finset.mem_filter.mp ha).2
  · exact fun k _ => Nat.sqrt_eq' k
  · exact fun a ha => congrArg g (Finset.mem_filter.mp ha).2.symm

private theorem prefix_succ_list (f : ℕ → ℕ) (K : ℕ) :
    ∑ k ∈ Icc 1 K, (f k:ℤ) = (((List.range K).map fun i => f (i+1)).sum:ℕ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega),List.range_succ,List.map_append,List.sum_append]
    simp [ih]

theorem square_lift_summatory (d X : ℕ) :
    ∑ n ∈ Icc 1 X, (onSquares (zeta : ArithmeticFunction ℤ)*rootArithmetic d) n =
      (squareLiftTotal d X:ℤ) := by
  rw [summatory_convolution,square_supported_prefix]
  simp only [sum_local_roots]
  exact prefix_succ_list (fun k => (rootTable d (X/k^2)).length) X.sqrt

#print axioms square_lift_summatory

private def afHead (f : ArithmeticFunction ℤ) (V : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n≤V then f n else 0,by simp⟩

private theorem sum_head (f : ℕ → ℤ) (V N : ℕ) :
    ∑ n ∈ Icc 1 N, (if n≤V then f n else 0)=∑ n ∈ Icc 1 (min V N), f n := by
  rw [←Finset.sum_filter]
  congr 1
  ext n
  simp [and_assoc,and_comm]

private theorem sum_zeta_Icc (N : ℕ) :
    ∑ n ∈ Icc 1 N, ((zeta : ArithmeticFunction ℤ) n)=(N:ℤ) := by
  calc
    _ = ∑ _n ∈ Icc 1 N, (1:ℤ) := by
      apply Finset.sum_congr rfl
      intro n hn
      have := (Finset.mem_Icc.mp hn).1
      simp [zeta_apply_ne (by omega : n≠0)]
    _ = _ := by simp

private theorem sum_head_product (f : ArithmeticFunction ℤ) {V X : ℕ} (vx : V≤X) :
    ∑ n ∈ Icc 1 X, (afHead f V * (zeta : ArithmeticFunction ℤ)) n =
      ∑ b ∈ Icc 1 V, f b * (X/b:ℕ) := by
  rw [summatory_convolution]
  simp_rw [sum_zeta_Icc]
  simp only [afHead,coe_mk,ite_mul,zero_mul,sum_head,min_eq_left vx]

private theorem partial_tail (f : ArithmeticFunction ℤ) (V N : ℕ) :
    ∑ n ∈ Icc 1 N, (f-afHead f V) n =
    (∑ n ∈ Icc 1 N, f n) - ∑ n ∈ Icc 1 (min V N), f n := by
  change (∑ n ∈ Icc 1 N, (f n - (if n≤V then f n else 0)))=_
  rw [Finset.sum_sub_distrib,sum_head]

/-- The loss from discarding character arguments beyond V uses only a
bound on ordinary partial sums and the number of hyperbola rows. -/
theorem hyperbola_truncation (f : ArithmeticFunction ℤ) {q V X : ℕ} (vx : V≤X)
    (cancel : ∀ n : ℕ, |∑ i ∈ Icc 1 n, f i|≤(q:ℤ)) :
    |(∑ n ∈ Icc 1 X, (f*(zeta : ArithmeticFunction ℤ)) n) -
      ∑ b ∈ Icc 1 V, f b * (X/b:ℕ)| ≤ 2*(q:ℤ)*(X/(V+1):ℕ) := by
  rw [←sum_head_product f vx,←Finset.sum_sub_distrib]
  have subeval (g h : ArithmeticFunction ℤ) (n : ℕ) : g n-h n=(g-h) n := rfl
  simp_rw [subeval,←sub_mul]
  rw [mul_comm,summatory_convolution]
  have z (a : ℕ) (ha : a ∈ Icc 1 X) : (zeta : ArithmeticFunction ℤ) a=1 := by
    have pos := (Finset.mem_Icc.mp ha).1
    simp [zeta_apply_ne (by omega : a≠0)]
  calc
    _ ≤ ∑ a ∈ Icc 1 X, |(zeta : ArithmeticFunction ℤ) a * ∑ b ∈ Icc 1 (X/a), (f-afHead f V) b| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Icc 1 X, (if a≤X/(V+1) then 2*(q:ℤ) else 0) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [z a ha,one_mul,partial_tail]
      split
      · exact (abs_sub _ _).trans (by linarith [cancel (X/a),cancel (min V (X/a))])
      · have ap := (Finset.mem_Icc.mp ha).1
        have h : X/a≤V := by
          by_contra! high
          have := (Nat.le_div_iff_mul_le (by omega : 0<a)).mp high
          have low := (Nat.le_div_iff_mul_le (by omega : 0<V+1)).mpr (by simpa [Nat.mul_comm] using this)
          omega
        simp [min_eq_right h]
    _ = _ := by rw [sum_head,min_eq_left (Nat.div_le_self ..)]; simp [mul_comm]

/-- The finite harmonic moment before taking its ordered limit. -/
noncomputable def harmonicPrefix (f : ArithmeticFunction ℤ) (V : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 V, (f n:ℝ)/(n:ℝ)

theorem hyperbola_mean_error (f : ArithmeticFunction ℤ) {q V X : ℕ} (vx : V≤X) (xp : 0<X)
    (unit : ∀ i : ℕ, |f i|≤1) (cancel : ∀ n : ℕ, |∑ i ∈ Icc 1 n, f i|≤(q:ℤ)) :
    |(∑ n ∈ Icc 1 X, ((f*(zeta : ArithmeticFunction ℤ)) n:ℝ))/(X:ℝ)-harmonicPrefix f V| ≤
    (V:ℝ)/X+2*(q:ℝ)/(V+1:ℕ) := by
  let A : ℝ := ∑ n ∈ Icc 1 X, ((f*(zeta : ArithmeticFunction ℤ)) n:ℝ)
  let H : ℝ := ∑ b ∈ Icc 1 V, (f b:ℝ)*(X/b:ℕ)
  have tail : |A-H|≤2*(q:ℝ)*(X/(V+1):ℕ) := by
    have t := hyperbola_truncation f vx cancel
    have h := (Int.cast_le (R := ℝ)).mpr t
    push_cast at h
    exact h
  have head : |H-(X:ℝ)*harmonicPrefix f V|≤V := by
    unfold H harmonicPrefix
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _b ∈ Icc 1 V, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro b hb
        have bp := (Finset.mem_Icc.mp hb).1
        have pos : (0:ℝ)<b := by exact_mod_cast bp
        have l : ((X/b:ℕ):ℝ)≤(X:ℝ)/b := (le_div_iff₀ pos).mpr (by exact_mod_cast Nat.div_mul_le_self X b)
        have h : (X:ℝ)/b<((X/b:ℕ):ℝ)+1 := (div_lt_iff₀ pos).mpr (by
          exact_mod_cast (by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ X (by omega : 0<b) : X<(X/b+1)*b))
        rw [show (f b:ℝ)*(X/b:ℕ)-(X:ℝ)*((f b:ℝ)/b) =
            (f b:ℝ)*(((X/b:ℕ):ℝ)-(X:ℝ)/b) by ring,abs_mul]
        exact (mul_le_mul (by exact_mod_cast unit b : |(f b:ℝ)|≤1)
          (abs_le.mpr ⟨by linarith,by linarith⟩ : |((X/b:ℕ):ℝ)-(X:ℝ)/b|≤1) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
      _ = _ := by simp
  have pos : (0:ℝ)<X := by exact_mod_cast xp
  have vpos : (0:ℝ)<(V+1:ℕ) := by positivity
  have frac : ((X/(V+1):ℕ):ℝ)≤(X:ℝ)/(V+1:ℕ) := (le_div_iff₀ vpos).mpr (by exact_mod_cast Nat.div_mul_le_self X (V+1))
  have t := tail.trans (mul_le_mul_of_nonneg_left frac (by positivity))
  have combined := (abs_sub_le A H (X*harmonicPrefix f V)).trans (add_le_add t head)
  change |A/X-harmonicPrefix f V|≤_
  rw [div_sub' pos.ne',abs_div,abs_of_pos pos,div_le_iff₀ pos]
  apply combined.trans
  rw [add_mul,div_mul_cancel₀ _ pos.ne']
  apply le_of_eq
  ring

#print axioms hyperbola_mean_error

private theorem residue_inverse {q n : ℕ} (qp : 1<q) (cop : n.Coprime q) :
    ∃ m : ℕ, n*m%q=1 := by
  have : NeZero q := ⟨by omega⟩
  let u := ZMod.unitOfCoprime n cop
  let m := ((u⁻¹ : (ZMod q)ˣ) : ZMod q).val
  have eq : ((n*m:ℕ):ZMod q)=1 := by
    rw [Nat.cast_mul]
    change (n:ZMod q)*(((u⁻¹ : (ZMod q)ˣ) : ZMod q).val:ZMod q)=1
    rw [ZMod.natCast_zmod_val,←ZMod.coe_unitOfCoprime n cop]
    exact u.mul_inv
  exact ⟨m,by simpa only [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt qp] using congrArg ZMod.val eq⟩

theorem complete_period_cancel {q : ℕ} (qp : 1<q) (f : ℕ → ℤ)
    (period : ∀ i, f i=f (i%q)) (mul : ∀ i j, f (i*j)=f i*f j)
    (neg : ∃ n, n.Coprime q ∧ f n= -1) : ∑ i ∈ range q, f i=0 := by
  obtain ⟨n,cop,sign⟩ := neg
  obtain ⟨m,inv⟩ := residue_inverse qp cop
  have undo {a b i : ℕ} (ab : a*b%q=1) (h : i<q) : a*(b*i%q)%q=i := by
    rw [Nat.mul_mod_mod,←Nat.mul_assoc,←Nat.mod_mul_mod,ab,Nat.one_mul,Nat.mod_eq_of_lt h]
  have perm : ∑ i ∈ range q, f (n*i%q)=∑ i ∈ range q, f i := by
    apply Finset.sum_nbij' (fun i => n*i%q) (fun i => m*i%q)
    · exact fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · exact fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · exact fun i hi => undo (by simpa [Nat.mul_comm] using inv) (Finset.mem_range.mp hi)
    · exact fun i hi => undo inv (Finset.mem_range.mp hi)
    · exact fun _ _ => rfl
  simp_rw [←period (n*_),mul,sign,neg_one_mul,Finset.sum_neg_distrib] at perm
  omega

theorem bounded_periodic_prefix {q : ℕ} (qp : 0<q) (f : ℕ → ℤ)
    (period : ∀ i, f i=f (i%q)) (unit : ∀ i, |f i|≤1)
    (zero : ∑ i ∈ range q, f i=0) (N : ℕ) : |∑ i ∈ range N, f i|≤(q:ℤ) := by
  have shift (k i : ℕ) : f (k*q+i)=f i := by
    calc f (k*q+i)=f ((k*q+i)%q) := period _
         _ = f (i%q) := by rw [Nat.mul_add_mod_self_right]
         _ = f i := (period _).symm
  have whole (k : ℕ) : ∑ i ∈ range (k*q), f i=0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,Finset.sum_range_add,ih,zero_add]; simpa only [shift] using zero
  have decomp : N=N/q*q+N%q := by rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  calc |∑ i ∈ range N, f i| = |∑ i ∈ range (N%q), f i| := by
         conv_lhs => rw [decomp,Finset.sum_range_add,whole,zero_add]
         simp only [shift]
       _ ≤ ∑ i ∈ range (N%q), |f i| := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _i ∈ range (N%q), (1:ℤ) := Finset.sum_le_sum (fun i _ => unit i)
       _ ≤ q := by simp; exact_mod_cast (Nat.mod_lt N qp).le

#print axioms bounded_periodic_prefix
open Filter
open scoped Topology

theorem prefix_as_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ i ∈ Icc 1 N, f i = ∑ j ∈ range N, f (j+1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega),sum_range_succ,ih]

/-- A bounded sequence of partial character sums gives an ordered harmonic
limit. No unconditional summability of the harmonic character series is used. -/
theorem harmonicPrefix_has_limit (f : ArithmeticFunction ℤ) {q : ℕ}
    (can : ∀ n, |∑ i ∈ Icc 1 n, f i|≤(q:ℤ)) :
    ∃ L : ℝ, Tendsto (harmonicPrefix f) atTop (𝓝 L) := by
  let w (i : ℕ) : ℝ := 1/((i:ℝ)+1)
  let z (i : ℕ) : ℝ := f (i+1)
  have anti : Antitone w := by
    intro i j ij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ ij)
  have vanish : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have bounded (n : ℕ) : ‖∑ i ∈ range n, z i‖≤(q:ℝ) := by
    rw [Real.norm_eq_abs]; dsimp [z]
    have b := can n
    rw [prefix_as_range] at b
    exact_mod_cast b
  have cs := anti.cauchySeq_series_mul_of_tendsto_zero_of_bounded vanish bounded
  obtain ⟨L,h⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨L,h.congr fun n => ?_⟩
  rw [harmonicPrefix,prefix_as_range]
  simp [w,z,div_eq_mul_inv,mul_comm]

theorem hyperbola_mean_tendsto (f : ArithmeticFunction ℤ) {q : ℕ} {L : ℝ}
    (unit : ∀ i : ℕ, |f i|≤1) (can : ∀ n, |∑ i ∈ Icc 1 n, f i|≤(q:ℤ))
    (lim : Tendsto (harmonicPrefix f) atTop (𝓝 L)) :
    Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, ((f*(zeta : ArithmeticFunction ℤ)) n:ℝ))/(X:ℝ))
      atTop (𝓝 L) := by
  have top : Tendsto Nat.sqrt atTop atTop := tendsto_atTop.mpr fun b => eventually_atTop.mpr
    ⟨b*b,fun n hn => Nat.le_sqrt.mpr hn⟩
  have error := (tendsto_natCast_atTop_atTop (R := ℝ)).comp top
  have zero : Tendsto (fun n : ℕ => (1+2*(q:ℝ))/(n.sqrt:ℝ)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop error _
  let A (X : ℕ) := (∑ n ∈ Icc 1 X, ((f*(zeta : ArithmeticFunction ℤ)) n:ℝ))/(X:ℝ)
  suffices h : Tendsto (fun X => A X-harmonicPrefix f X.sqrt) atTop (𝓝 0) by
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h.add (lim.comp top)
  apply squeeze_zero_norm' _ zero
  filter_upwards [eventually_ge_atTop 1] with X xp
  let v := X.sqrt
  have vp : 0<v := by apply Nat.le_sqrt.mpr; simpa using xp
  have xx : (0:ℝ)<X := by exact_mod_cast xp
  have vv : (0:ℝ)<v := by exact_mod_cast vp
  have sqr : (v:ℝ)*v≤X := by exact_mod_cast Nat.sqrt_le X
  have e := hyperbola_mean_error f (V := v) (Nat.sqrt_le_self X) xp unit can
  rw [Real.norm_eq_abs]
  apply e.trans
  change (v:ℝ)/X+2*q/((v+1:ℕ):ℝ)≤_
  rw [add_div]
  apply add_le_add
  · apply (div_le_div_iff₀ xx vv).mpr
    simpa using sqr
  · exact div_le_div_of_nonneg_left (by positivity) vv (by exact_mod_cast Nat.le_succ v)

#print axioms hyperbola_mean_tendsto
end Erdos1148
