import Std

namespace Erdos1148

def Represented (n : Int) : Prop :=
  ∃ x y z : Int, n = x^2 + y^2 - z^2 ∧ max (max (x^2) (y^2)) (z^2) ≤ n

def Statement : Prop := ∃ N : Int, ∀ n : Int, N ≤ n → Represented n

private theorem square_le {a k : Int} (h₁ : -k ≤ a) (h₂ : a ≤ k) :
    a^2 ≤ k^2 := by
  have h := Int.mul_nonneg (show 0 ≤ k-a by omega) (show 0 ≤ k+a by omega)
  grind

private theorem makeRep {n k y z : Int} (hk : k^2 ≤ n)
    (hy₁ : -k ≤ y) (hy₂ : y ≤ k) (hz₁ : -k ≤ z) (hz₂ : z ≤ k)
    (he : n = k^2 + y^2 - z^2) : Represented n := by
  refine ⟨k,y,z,he,?_⟩
  have := square_le hy₁ hy₂
  have := square_le hz₁ hz₂
  omega

theorem floor_construction (n k : Int) (hk : 2 ≤ k) (h₁ : k^2 ≤ n)
    (h₂ : n < (k+1)^2) (h : (n-k^2)%2 = 1 ∨ (n-k^2)%4 = 0) :
    Represented n := by
  have bound : n-k^2 ≤ 2*k := by grind
  rcases h with h | h
  · let t := (n-k^2)/2
    have ht : n-k^2 = 2*t+1 := by dsimp [t]; omega
    apply makeRep h₁ (y := t+1) (z := t) <;> first | omega | grind
  · let t := (n-k^2)/4
    have ht : n-k^2 = 4*t := by dsimp [t]; omega
    apply makeRep h₁ (y := t+1) (z := t-1) <;> first | omega | grind

theorem partial_result (n : Int) (hn : 4 ≤ n)
    (h : n%4 = 0 ∨ n%4 = 1 ∨ (n-(n.toNat.sqrt : Int)^2)%2 = 1) :
    Represented n := by
  let k : Int := n.toNat.sqrt
  have lo := Nat.sqrt_le n.toNat
  have hi := Nat.lt_succ_sqrt n.toNat
  have h₁ : k^2 ≤ n := by
    dsimp [k]
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, ← Int.natCast_mul]
    omega
  have h₂ : n < (k+1)^2 := by
    dsimp [k]
    change n < (↑(n.toNat.sqrt.succ) : Int)^2
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, ← Int.natCast_mul]
    omega
  have hk0 : 0 ≤ k := Int.natCast_nonneg _
  have hk : 2 ≤ k := by
    by_cases hh : 2 ≤ k
    · exact hh
    have : k = 0 ∨ k = 1 := by omega
    grind
  apply floor_construction n k hk h₁ h₂
  have parity : k^2 % 4 = 0 ∨ k^2 % 4 = 1 := by
    have hh : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
    rcases hh with hh | hh
    · left
      have : k^2 = 4*((k/2)^2) := by grind
      omega
    · right
      have : k^2 = 4*((k/2)^2+k/2)+1 := by grind
      omega
  change n%4 = 0 ∨ n%4 = 1 ∨ (n-k^2)%2 = 1 at h
  omega

private theorem of_sq_le {a b : Int} (hb : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := by
  by_cases hh : a ≤ b
  · exact hh
  have := Int.mul_pos (show 0 < a-b by omega) (show 0 < a+b by omega)
  grind

private theorem of_sq_lt {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^2 < (b+1)^2) : a ≤ b := by
  by_cases hh : a ≤ b
  · exact hh
  have := square_le (show -a ≤ b+1 by omega) (show b+1 ≤ a by omega)
  omega

theorem factor_criterion (n k : Int) (hk : 0 ≤ k) (lo : k^2 ≤ n)
    (hi : n < (k+1)^2) :
    Represented n ↔ ∃ x u v : Int, 0 ≤ x ∧ x ≤ k ∧ 0 ≤ u ∧ u ≤ v ∧
      u%2 = v%2 ∧ u+v ≤ 2*k ∧ n = x^2+u*v := by
  constructor
  · rintro ⟨a,b,c,he,hmax⟩
    let x := max a (-a)
    let y := max b (-b)
    let z := max c (-c)
    have hnorm : x^2 = a^2 ∧ y^2 = b^2 ∧ z^2 = c^2 := by
      dsimp [x,y,z]
      grind
    have pos : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z := by dsimp [x,y,z]; omega
    have hxy : x ≤ k ∧ y ≤ k := by
      have hx : x^2 ≤ n := by omega
      have hy : y^2 ≤ n := by omega
      exact ⟨of_sq_lt pos.1 hk (by omega), of_sq_lt pos.2.1 hk (by omega)⟩
    have hzy : z ≤ y := by
      have hx : a^2 ≤ n := by omega
      exact of_sq_le pos.2.1 (by omega)
    exact ⟨x,y-z,y+z,by omega,by omega,by omega,by omega,by omega,by omega,by grind⟩
  · rintro ⟨x,u,v,hx,hxk,hu,huv,hpar,hs,he⟩
    let y := (v+u)/2
    let z := (v-u)/2
    have hsum : y+z = v ∧ y-z = u := by dsimp [y,z]; omega
    have hy : -k ≤ y ∧ y ≤ k := by omega
    have hz : -k ≤ z ∧ z ≤ k := by omega
    have hx' := square_le (show -k ≤ x by omega) hxk
    have hy' := square_le hy.1 hy.2
    have hz' := square_le hz.1 hz.2
    exact ⟨x,y,z,by grind,by omega⟩

/-- If both factors exceed the displacement sufficiently, their sum fits in the box. -/
theorem shifted_factors (n k j u v : Int) (hj : 0 ≤ j) (hk : 2*j+2 ≤ k)
    (lo : k^2 ≤ n) (hi : n < (k+1)^2)
    (hu : j+2 ≤ u) (hv : j+2 ≤ v) (hp : u%2 = v%2)
    (hm : n-(k-j)^2 = u*v) : Represented n := by
  have hprod := Int.mul_nonneg (show 0 ≤ u-(j+2) by omega)
    (show 0 ≤ v-(j+2) by omega)
  have hs : u+v ≤ 2*k := by
    by_cases hh : u+v ≤ 2*k
    · exact hh
    have hbad := Int.mul_pos (show 0 < u+v-2*k by omega) (show 0 < j+2 by omega)
    grind
  apply (factor_criterion n k (by omega) lo hi).mpr
  by_cases huv : u ≤ v
  · exact ⟨k-j,u,v,by omega,by omega,by omega,huv,hp,hs,by omega⟩
  · exact ⟨k-j,v,u,by omega,by omega,by omega,by omega,hp.symm,by omega,by grind⟩

/-- Positive-factor definition, avoiding a dependency on a prime-number library. -/
def Composite (m : Int) : Prop := ∃ u v : Int, 2 ≤ u ∧ 2 ≤ v ∧ m = u*v

theorem second_square (n k : Int) (hk : 4 ≤ k) (lo : k^2 ≤ n)
    (hi : n < (k+1)^2) (hr : (n-k^2)%4 = 2)
    (hc : Composite (n-(k-1)^2)) : Represented n := by
  obtain ⟨u,v,hu,hv,hm⟩ := hc
  have he : (k-1)^2 = k^2-2*k+1 := by grind
  have hodd : (u*v)%2 = 1 := by omega
  rw [Int.mul_emod] at hodd
  have hp : u%2 = 1 ∧ v%2 = 1 := by
    have h1 : u%2 = 0 ∨ u%2 = 1 := by omega
    have h2 : v%2 = 0 ∨ v%2 = 1 := by omega
    grind
  exact shifted_factors n k 1 u v (by decide) (by omega) lo hi
    (by omega) (by omega) (by omega) hm

theorem exceptional_prime (n k : Int) (hk : 4 ≤ k) (lo : k^2 ≤ n)
    (hi : n < (k+1)^2) (h : ¬ Represented n) :
    (n-k^2)%4 = 2 ∧ 1 < n-(k-1)^2 ∧ ¬ Composite (n-(k-1)^2) := by
  have hr : (n-k^2)%4 = 2 := by
    by_cases hh : (n-k^2)%4 = 2
    · exact hh
    exact False.elim (h (floor_construction n k (by omega) lo hi (by omega)))
  refine ⟨hr, ?_, fun hc => h (second_square n k hk lo hi hr hc)⟩
  grind

private theorem odd_factors {u v : Int} (hm : (u*v)%2 = 1) :
    u%2 = 1 ∧ v%2 = 1 := by
  rw [Int.mul_emod] at hm
  have : u%2 = 0 ∨ u%2 = 1 := by omega
  have : v%2 = 0 ∨ v%2 = 1 := by omega
  grind

def Prime (m : Int) : Prop := 1 < m ∧ ¬ Composite m

theorem two_prime_obstructions (n k : Int) (hk : 8 ≤ k) (lo : k^2 ≤ n)
    (hi : n < (k+1)^2) (hn : ¬ Represented n) :
    Prime (n-(k-1)^2) ∧
      (Prime (n-(k-3)^2) ∨ ∃ q : Int, Prime q ∧ n-(k-3)^2 = 3*q) := by
  obtain ⟨hr,hp,hpc⟩ := exceptional_prime n k (by omega) lo hi hn
  refine ⟨⟨hp,hpc⟩, ?_⟩
  let m := n-(k-3)^2
  have he : m = n-k^2+6*k-9 := by dsimp [m]; grind
  have hm : 27 < m := by omega
  have ho : m%2 = 1 := by omega
  have block (a b : Int) (ha : 5 ≤ a) (hb : 5 ≤ b) (hab : m = a*b) : False := by
    have hpar := odd_factors (u := a) (v := b) (by omega)
    exact hn (shifted_factors n k 3 a b (by decide) (by omega) lo hi ha hb (by omega) hab)
  by_cases hc : Composite m
  · obtain ⟨a,b,ha,hb,hab⟩ := hc
    have hpar := odd_factors (u := a) (v := b) (by omega)
    have hh : a = 3 ∨ b = 3 := by
      by_cases h : a = 3
      · exact Or.inl h
      by_cases h' : b = 3
      · exact Or.inr h'
      exact False.elim (block a b (by omega) (by omega) hab)
    have hq : ∃ q : Int, 1 < q ∧ m = 3*q := by
      rcases hh with hh | hh
      · exact ⟨b,by omega,by grind⟩
      · exact ⟨a,by omega,by grind⟩
    obtain ⟨q,hq,heq⟩ := hq
    refine Or.inr ⟨q,⟨hq,?_⟩,heq⟩
    rintro ⟨c,d,hc,hd,hcd⟩
    have hpar' := odd_factors (u := c) (v := d) (by omega)
    by_cases h : 5 ≤ d
    · exact block (3*c) d (by omega) h (by grind)
    have hd' : d = 3 := by omega
    exact block c (3*d) (by grind) (by omega) (by grind)
  · exact Or.inl ⟨by omega, hc⟩

/-- The two residuals determine both the square interval and the integer. -/
theorem recover_from_residuals (n k p m : Int) (hp : p = n-(k-1)^2)
    (hm : m = n-(k-3)^2) : 4*k = m-p+8 ∧ n = p+(k-1)^2 := by
  grind

theorem residual_sizes (n k : Int) (hi : n < (k+1)^2) :
    n-(k-1)^2 < 4*k ∧ n-(k-3)^2 < 8*k := by grind

/-- Scaling any one bounded point also scales its represented integer. -/
theorem square_multiple (n h : Int) (hn : Represented n) : Represented (h^2*n) := by
  obtain ⟨x,y,z,he,hm⟩ := hn
  have hh : 0 ≤ h*h := by
    by_cases hpos : 0 ≤ h
    · exact Int.mul_nonneg hpos hpos
    have := Int.mul_nonneg (show 0 ≤ -h by omega) (show 0 ≤ -h by omega)
    grind
  have lift (a : Int) (ha : a^2 ≤ n) : (h*a)^2 ≤ h^2*n := by
    have := Int.mul_nonneg hh (show 0 ≤ n-a^2 by omega)
    grind
  exact ⟨h*x,h*y,h*z,by grind,by
    have := lift x (by omega)
    have := lift y (by omega)
    have := lift z (by omega)
    omega⟩

/-- The unbounded equation even has a solution with two consecutive coordinates. -/
theorem primitive_unbounded (n : Int) :
    ∃ x y z : Int, n = x^2+y^2-z^2 ∧ y-z = 1 := by
  let x := 1-n%2
  let t := (n-x^2)/2
  have hx : x^2 = x := by
    have : x = 0 ∨ x = 1 := by dsimp [x]; omega
    grind
  have ht : n-x^2 = 2*t+1 := by dsimp [t,x] at *; omega
  exact ⟨x,t+1,t,by grind,by omega⟩

/-- An integer certificate for the compact patch used in the weighted count.
Here u=y-z and v=y+z.  The denominator 100 does not require real arithmetic. -/
theorem patch_certificate (n x u v : Int) (hx : 0 < x) (hu : 0 < u)
    (he : n = x^2+u*v) (hp : u%2 = v%2)
    (hxlo : 74^2*n ≤ 100^2*x^2) (hxhi : 100^2*x^2 ≤ 76^2*n)
    (hulo : 49^2*n ≤ 100^2*u^2) (huhi : 100^2*u^2 ≤ 51^2*n) :
    Represented n := by
  have hn : 0 < n := by
    have := Int.mul_pos hx hx
    grind
  have hprod : 10000*(u*v) = 10000*(n-x^2) := by grind
  have hv0 : 0 ≤ v := by
    by_cases h : 0 ≤ v
    · exact h
    have := Int.mul_neg_of_pos_of_neg hu (show v < 0 by omega)
    grind
  have hv : v ≤ 2*u := by
    by_cases h : v ≤ 2*u
    · exact h
    have := Int.mul_pos hu (show 0 < v-2*u by omega)
    grind
  let y := (v+u)/2
  let z := (v-u)/2
  have hyz : 2*y = v+u ∧ 2*z = v-u := by dsimp [y,z]; omega
  have hs : (2*y)^2 ≤ (3*u)^2 := square_le (by omega) (by omega)
  have ht : (2*z)^2 ≤ (3*u)^2 := square_le (by omega) (by omega)
  refine ⟨x,y,z,by grind,?_⟩
  have h1 : x^2 ≤ n := by grind
  have h2 : y^2 ≤ n := by grind
  have h3 : z^2 ≤ n := by grind
  omega

#print axioms square_multiple
#print axioms primitive_unbounded
#print axioms patch_certificate
#print axioms recover_from_residuals
#print axioms residual_sizes
#print axioms two_prime_obstructions
#print axioms shifted_factors
#print axioms second_square
#print axioms exceptional_prime
#print axioms factor_criterion
#print axioms partial_result

private theorem isqrt_bounds (n : Int) (hn : 0 ≤ n) :
    ∃ m : Int, 0 ≤ m ∧ m^2 ≤ n ∧ n < (m+1)^2 := by
  refine ⟨(n.toNat.sqrt : Int),Int.natCast_nonneg _,?_,?_⟩
  · have := Nat.sqrt_le n.toNat
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, ← Int.natCast_mul]
    omega
  · have := Nat.lt_succ_sqrt n.toNat
    change n < (↑(n.toNat.sqrt.succ) : Int)^2
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, ← Int.natCast_mul]
    omega

private theorem box_mul {a b A B : Int} (ha : -A ≤ a ∧ a ≤ A)
    (hb : -B ≤ b ∧ b ≤ B) : -(A*B) ≤ a*b ∧ a*b ≤ A*B := by
  have hp : ∀ x y : Int, 0 ≤ x → 0 ≤ y → 0 ≤ x*y := fun _ _ => Int.mul_nonneg
  by_cases h : 0 ≤ a
  · have := hp a (B+b) h (by omega)
    have := hp a (B-b) h (by omega)
    have := hp (A-a) B (by omega) (by omega)
    grind
  · have := hp (-a) (B+b) (by omega) (by omega)
    have := hp (-a) (B-b) (by omega) (by omega)
    have := hp (A+a) B (by omega) (by omega)
    grind

private theorem sq_error {m E L x i : Int} (hm : 0 ≤ m) (hE : E ≤ m)
    (hi : -L ≤ i ∧ i ≤ L) (hx : -E ≤ x-i*m ∧ x-i*m ≤ E) :
    -((2*L+1)*m*E) ≤ x^2-i^2*m^2 ∧ x^2-i^2*m^2 ≤ (2*L+1)*m*E := by
  have him := box_mul hi (b := m) (B := m) (by omega)
  have hb : -((2*L+1)*m) ≤ x+i*m ∧ x+i*m ≤ (2*L+1)*m := by grind
  have := box_mul hx hb
  grind

private theorem sign_form {m E L d x y i j : Int} (hm : 0 < m) (hE : E ≤ m)
    (hd : 0 ≤ d) (hb : (1+d)*(2*L+1)*E < m)
    (hi : -L ≤ i ∧ i ≤ L) (hj : -L ≤ j ∧ j ≤ L)
    (hx : -E ≤ x-i*m ∧ x-i*m ≤ E) (hy : -E ≤ y-j*m ∧ y-j*m ≤ E) :
    (d*j^2 < i^2 → d*y^2 < x^2) ∧ (i^2 < d*j^2 → x^2 < d*y^2) := by
  have h1 := sq_error (by omega : 0 ≤ m) hE hi hx
  have h2 := sq_error (by omega : 0 ≤ m) hE hj hy
  have h3 := box_mul (a := d) (A := d) (by omega) h2
  have h4 := Int.mul_pos hm (show 0 < m-(1+d)*(2*L+1)*E by omega)
  have h5 := Int.mul_nonneg (by omega : 0 ≤ m) (by omega : 0 ≤ m)
  constructor <;> intro h
  · have := Int.mul_nonneg (show 0 ≤ i^2-d*j^2-1 by omega) h5
    grind
  · have := Int.mul_nonneg (show 0 ≤ d*j^2-i^2-1 by omega) h5
    grind

private theorem root_lower {n m K : Int} (hm : 0 ≤ m) (h : n < (m+1)^2)
    (hk : K^2 ≤ n) : K ≤ m := by
  by_cases hh : K ≤ m
  · exact hh
  have := Int.mul_nonneg (show 0 ≤ K-(m+1) by omega) (show 0 ≤ K+(m+1) by omega)
  grind

/-- Round the difference of squares L²-w² near s+2km in the required parity class. -/
private theorem build_matrix (k R s : Int) (hk : 1 ≤ k) (hR : 1 ≤ R)
    (hs : ((1000*R+k+10)^2)^2 ≤ s) (odd : s%2 = 1) (d : Int) :
    ∃ m E a b c : Int, 0 < m ∧ E ≤ m ∧ R*E < m ∧
    -E ≤ a-m ∧ a-m ≤ E ∧ -E ≤ b-m ∧ b-m ≤ E ∧
    -(E-4)/2 ≤ c-k*m ∧ c-k*m ≤ (E-4)/2 ∧
    -(E-4)/2 ≤ a-m ∧ a-m ≤ (E-4)/2 ∧
    -(E-4)/2 ≤ b-m ∧ b-m ≤ (E-4)/2 ∧
    4 ≤ E ∧ a*b-2*c = s ∧ a%2 = 1 ∧ b%2 = 1 ∧ c%2 = (1-d)%2 := by
  let K := 1000*R+k+10
  have K0 : 0 ≤ K := by dsimp [K]; omega
  have K2 := Int.mul_nonneg K0 K0
  have K4 := Int.mul_nonneg K2 K2
  obtain ⟨m,hm,hm1,hm2⟩ := isqrt_bounds s (by grind)
  have hKm := root_lower hm hm2 hs
  obtain ⟨q,hq,hq1,hq2⟩ := isqrt_bounds m hm
  have hKq := root_lower hq hq2 hKm
  let L := m+k+2+((1+(s-1)/2+(1-d)-(m+k+2))%2)
  have hL : m+k+2 ≤ L ∧ L ≤ m+k+3 := by dsimp [L]; omega
  let D := L^2-s-2*k*m
  have hD : 0 ≤ D ∧ D ≤ 7*m := by
    have h1 := Int.mul_nonneg (show 0 ≤ L-(m+k+2) by omega) (show 0 ≤ L+(m+k+2) by omega)
    have h2 := Int.mul_nonneg (show 0 ≤ m+k+3-L by omega) (show 0 ≤ m+k+3+L by omega)
    have h3 := Int.mul_nonneg (show 0 ≤ q-(k+3) by omega) (show 0 ≤ q+(k+3) by omega)
    have h4 := Int.mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ k by omega)
    dsimp [D]
    grind
  obtain ⟨j,hj,hj1,hj2⟩ := isqrt_bounds D hD.1
  have hjq : j ≤ 3*(q+1) := by
    by_cases h : j ≤ 3*(q+1)
    · exact h
    have := Int.mul_pos (show 0 < j-3*(q+1) by omega) (show 0 < j+3*(q+1) by omega)
    have := Int.mul_nonneg (show 0 ≤ q+1 by omega) (show 0 ≤ q+1 by omega)
    grind
  let w := j+((L-j-1)%4)
  let a := L-w
  let b := L+w
  let c := (a*b-s)/2
  let E := 100*(q+k+10)
  have hE : R*E < m := by
    have h1 := Int.mul_nonneg (show 0 ≤ q-201*R by omega) hq
    have h2 := Int.mul_nonneg (show 0 ≤ R by omega) (show 0 ≤ q-k-10 by omega)
    dsimp [E]
    grind
  have hw : j ≤ w ∧ w ≤ j+3 := by dsimp [w]; omega
  have hab : a*b = L^2-w^2 := by dsimp [a,b]; grind
  have ha4 : a%4 = 1 := by dsimp [a,w]; omega
  have hb4 : b%4 = (s+2*(1-d))%4 := by dsimp [b,w,L]; omega
  have hp : (a*b)%4 = (s+2*(1-d))%4 := by rw [Int.mul_emod,ha4,hb4]; omega
  have hc : 2*c = a*b-s ∧ c%2 = (1-d)%2 := by dsimp [c]; omega
  have hcw := Int.mul_nonneg (show 0 ≤ j+3-w by omega) (show 0 ≤ j+3+w by omega)
  have hjw := Int.mul_nonneg (show 0 ≤ w-j by omega) (show 0 ≤ w+j by omega)
  have hc' : -6*j-9 ≤ 2*(c-k*m) ∧ 2*(c-k*m) ≤ 2*j+1 := by dsimp [D] at *; grind
  have he0 : 4 ≤ E := by dsimp [E]; omega
  have := Int.mul_nonneg (show 0 ≤ R-1 by omega) (show 0 ≤ E by omega)
  refine ⟨m,E,a,b,c,by grind,by grind,hE,?_⟩
  dsimp [a,b,E] at *
  omega

private theorem mod_sq (x : Int) : x^2%2 = x%2 := by
  have hx : x%2 = 0 ∨ x%2 = 1 := by omega
  have he : x^2 = x*x := by grind
  rw [he, Int.mul_emod]
  rcases hx with hh | hh <;> rw [hh] <;> decide

private theorem use_matrix (d k s : Int) (hd : 0 < d) (hk : 1 ≤ k)
    (hlo : k^2 < d) (hhi : d < (k+1)^2)
    (hs : ((1000*((1+d)*(2*(k+1)+1))+k+10)^2)^2 ≤ s)
    (odd : s%2 = 1) : Represented (d*s^2) := by
  let L := k+1
  let R := (1+d)*(2*L+1)
  have hR : 1 ≤ R := by
    have := Int.mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ 2*L+1 by dsimp [L]; omega)
    dsimp [R,L] at *
    grind
  obtain ⟨m,E,a,b,c,hm,he,hr,ha1,ha2,hb1,hb2,hc1,hc2,ha3,ha4,hb3,hb4,
    he4,hdet,hap,hbp,hcp⟩ := build_matrix k R s hk hR hs odd d
  let test (x y i j : Int) := @sign_form m E L d x y i j hm he (by omega) hr
  have hA := (test a 2 1 0 (by dsimp [L]; omega) (by dsimp [L]; omega)
    (by grind) (by grind)).1 (by grind)
  have hC := (test c b k 1 (by dsimp [L]; omega) (by dsimp [L]; omega)
    (by omega) (by grind)).2 (by grind)
  have hP := (test (a+c) (2+b) (1+k) 1 (by dsimp [L]; omega) (by dsimp [L]; omega)
    (by constructor <;> grind) (by constructor <;> grind)).1 (by grind)
  have hN := (test (a-c) (2-b) (1-k) (-1) (by dsimp [L]; omega) (by dsimp [L]; omega)
    (by constructor <;> grind) (by constructor <;> grind)).2 (by grind)
  let A := a^2-4*d
  let C := c^2-d*b^2
  let Y := a*c-2*d*b
  have hmod : A%2 = C%2 := by
    dsimp [A,C]
    have hb : (d*b^2)%2 = d%2 := by rw [Int.mul_emod,mod_sq,hbp]; omega
    have := mod_sq a
    have := mod_sq c
    omega
  let x := (A-C)/2
  let z := (A+C)/2
  have hlin : 2*x = A-C ∧ 2*z = A+C := by dsimp [x,z]; omega
  have hlin' : -x ≤ z ∧ z ≤ x ∧ -Y ≤ z ∧ z ≤ Y := by
    dsimp [A,C,Y] at *
    grind
  have eqn : d*s^2 = x^2+Y^2-z^2 := by
    have hh : s^2 = (a*b-2*c)^2 := by rw [hdet]
    have hx : (2*x)^2 = (A-C)^2 := by rw [hlin.1]
    have hz : (2*z)^2 = (A+C)^2 := by rw [hlin.2]
    dsimp [A,C,Y] at *
    grind
  have hz1 := square_le hlin'.1 hlin'.2.1
  have hz2 := square_le hlin'.2.2.1 hlin'.2.2.2
  exact ⟨x,Y,z,eqn,by omega⟩

theorem fixed_square_class (d : Int) (hd : 0 < d) :
    ∃ S : Int, ∀ s : Int, S ≤ s → Represented (d*s^2) := by
  obtain ⟨k,hk,hl,hh⟩ := isqrt_bounds d (by omega)
  by_cases eq : k^2 = d
  · refine ⟨1,fun s _ => ⟨k*s,0,0,?_,?_⟩⟩
    · grind
    · have hpos := Int.mul_nonneg (show 0 ≤ d by omega)
        (show 0 ≤ s*s by exact Int.mul_nonneg (by omega) (by omega))
      grind
  have hk1 : 1 ≤ k := by
    by_cases h : k = 0
    · grind
    · omega
  let U := ((1000*((1+d)*(2*(k+1)+1))+k+10)^2)^2
  refine ⟨max 4 U,fun s hs => ?_⟩
  by_cases odd : s%2 = 1
  · exact use_matrix d k s hd hk1 (by omega) hh (by omega) odd
  · have he : s = 2*(s/2) := by omega
    have he' : d*s^2 = 4*(d*(s/2)^2) := by grind
    have h1 := Int.mul_nonneg (show 0 ≤ s-2 by omega) (show 0 ≤ s+2 by omega)
    have h2 := Int.mul_nonneg (show 0 ≤ d-1 by omega) (Int.mul_nonneg (by omega : 0 ≤ s) (by omega : 0 ≤ s))
    exact partial_result _ (by grind) (Or.inl (by omega))

/-- A natural number has no square divisor greater than one. -/
def SquarefreeNat (d : Nat) : Prop := ∀ a b : Nat, d = a^2*b → a ≤ 1

theorem squarefree_decomposition (n : Nat) (hn : 0 < n) :
    ∃ d s : Nat, 0 < d ∧ 0 < s ∧ SquarefreeNat d ∧ n = d*s^2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : SquarefreeNat n
    · exact ⟨n,1,hn,by decide,h,by simp⟩
    · have ex : ∃ a b : Nat, n = a^2*b ∧ 1 < a := by
        apply Classical.byContradiction
        intro hh
        exact h (fun a b hab => by
          by_cases ha : a ≤ 1
          · exact ha
          · exact False.elim (hh ⟨a,b,hab,by omega⟩))
      obtain ⟨a,b,hab,ha⟩ := ex
      have hb : 0 < b := by
        by_cases h0 : b = 0
        · simp [h0] at hab
          omega
        · omega
      have ha2 : 2 ≤ a^2 := by
        have := Nat.mul_le_mul ha ha
        grind
      have hlt : b < n := by
        have := Nat.mul_le_mul_right b ha2
        grind
      obtain ⟨d,s,hd,hs,hsf,he⟩ := ih b hlt hb
      exact ⟨d,a*s,hd,Nat.mul_pos (by omega) hs,hsf,by grind⟩

def SquarefreeStatement : Prop :=
  ∃ D : Nat, ∀ d : Nat, D ≤ d → SquarefreeNat d → Represented (d : Int)

private theorem small_classes (D : Nat) :
    ∃ T : Int, ∀ d : Nat, 0 < d → d ≤ D → ∀ s : Int, T ≤ s → Represented ((d : Int)*s^2) := by
  induction D with
  | zero => exact ⟨1,fun d h hd => False.elim (by omega)⟩
  | succ D ih =>
    obtain ⟨t,h⟩ := ih
    obtain ⟨u,g⟩ := fixed_square_class ((D+1 : Nat) : Int) (by omega)
    refine ⟨max t u,fun d hd hd' s hs => ?_⟩
    by_cases e : d = D+1
    · exact e ▸ g s (by omega)
    · exact h d hd (by omega) s (by omega)

theorem statement_iff_squarefree : Statement ↔ SquarefreeStatement := by
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N.toNat, fun d hd _ => h _ (by omega)⟩
  · rintro ⟨D,h⟩
    obtain ⟨t,g⟩ := small_classes D
    let T := max 1 t
    refine ⟨max 1 ((D : Int)*T^2+1),fun n hn => ?_⟩
    obtain ⟨d,s,hd,hs,hsf,he⟩ := squarefree_decomposition n.toNat (by omega)
    have hcast := congrArg (fun a : Nat => (a : Int)) he
    have heq : n = (d : Int)*(s : Int)^2 := by
      simpa [Int.natCast_mul, Int.natCast_pow, Int.toNat_of_nonneg (show 0 ≤ n by omega),
        Int.ofNat_toNat, Int.max_def, show ¬n ≤ 0 by omega] using hcast
    rw [heq]
    by_cases large : D ≤ d
    · have hh := square_multiple (d : Int) (s : Int) (h d large hsf)
      rwa [Int.mul_comm] at hh
    · apply g d hd (by omega)
      by_cases enough : t ≤ (s : Int)
      · exact enough
      · have hT : (s : Int) < T := by dsimp [T]; omega
        have hh := Int.mul_nonneg (show 0 ≤ T-(s : Int) by omega) (show 0 ≤ T+(s : Int) by omega)
        have h1 := Int.mul_nonneg (show 0 ≤ (d : Int) by omega) hh
        have h2 := Int.mul_nonneg (show 0 ≤ (D : Int)-d by omega)
          (Int.mul_nonneg (show 0 ≤ T by omega) (show 0 ≤ T by omega))
        grind

theorem example_271803 : Represented 271803 := by
  exact ⟨408,350,131,by decide,by decide⟩

#print axioms fixed_square_class
#print axioms squarefree_decomposition
#print axioms statement_iff_squarefree
#print axioms example_271803
/-- Extract coordinates from a parity-compatible indefinite binary form.
Sign changes of the entire form and of its middle entry preserve its determinant. -/
private theorem positive_form (A Y C d : Int) (h : Y^2-A*C=d)
    (hA : 0 ≤ A) (hC : C ≤ 0) (hY : -(2*Y) ≤ A+C ∧ A+C ≤ 2*Y)
    (hp : A%2=C%2) : Represented d := by
  let x := (A-C)/2
  let z := (A+C)/2
  have hl : 2*x=A-C ∧ 2*z=A+C := by dsimp [x,z]; omega
  have h1 := square_le (a := z) (k := x) (by omega) (by omega)
  have h2 := square_le (a := z) (k := Y) (by omega) (by omega)
  have eq : d=x^2+Y^2-z^2 := by
    have hx : (2*x)^2=(A-C)^2 := by rw [hl.1]
    have hz : (2*z)^2=(A+C)^2 := by rw [hl.2]
    grind
  exact ⟨x,Y,z,eq,by omega⟩

/-- A single open region of unmarked binary forms works for all three
nonzero parity pairs of diagonal entries, and for the even-even case. The scale may be rational,
encoded by the common positive multiplier M. -/
theorem unmarked_patch (A Y C d M t : Int) (h : Y^2-A*C=d)
    (hM : 0 < M) (ht : 0 < t)
    (hA : -t ≤ 1000*(M*A-t) ∧ 1000*(M*A-t) ≤ t)
    (hY : -t ≤ 1000*(M*Y-t) ∧ 1000*(M*Y-t) ≤ t)
    (hC : -t ≤ 1000*(M*C+6*t) ∧ 1000*(M*C+6*t) ≤ t) : Represented d := by
  have pos (a b c : Int) (eq : b^2-a*c=d) (hp : a%2=c%2)
      (ha : 0 ≤ M*a) (hc : M*c ≤ 0) (hy : -(2*(M*b)) ≤ M*(a+c) ∧ M*(a+c) ≤ 2*(M*b)) :
      Represented d := by
    have cancel (x : Int) (hx : 0 ≤ M*x) : 0 ≤ x := by
      by_cases hh : 0 ≤ x
      · exact hh
      have := Int.mul_neg_of_pos_of_neg hM (show x < 0 by omega)
      omega
    exact positive_form a b c d eq (cancel a ha)
      (by have := cancel (-c) (by grind); omega)
      ⟨by have := cancel (a+c+2*b) (by grind); omega,
       by have := cancel (2*b-a-c) (by grind); omega⟩ hp
  by_cases h1 : A%2=1
  · by_cases h2 : C%2=1
    · apply pos (-(9*A+12*Y+4*C)) (6*A+7*Y+2*C) (-(4*A+4*Y+C)) <;>
        first | omega | grind
    · apply pos A (A+Y) (A+2*Y+C) <;> first | omega | grind
  · apply pos (4*A+4*Y+C) (-(2*A+3*Y+C)) (A+2*Y+C) <;> first | omega | grind

theorem near_seven_factors (u v : Int) (hu : 0 < u)
    (hr : -u ≤ 1000*(v-7*u) ∧ 1000*(v-7*u) ≤ u)
    : Represented (u*v) := by
  apply unmarked_patch u u (u-v) (u*v) 1 u (by grind) (by decide) hu <;>
    constructor <;> grind

#print axioms unmarked_patch
#print axioms near_seven_factors

/-- Consecutive shears of the form [1,2k,-r]. -/
theorem consecutive_shears (k r j : Int) (hr : 0 ≤ r) (hp : r%2=0)
    (hA : 0 ≤ 1+2*k*j-r*j^2)
    (hC : 1+2*k*(j+1)-r*(j+1)^2 ≤ 0)
    (hP : 0 ≤ 4+4*k*(2*j+1)-r*(2*j+1)^2) :
    Represented (k^2+r) := by
  let A := 1+2*k*j-r*j^2
  let C := 1+2*k*(j+1)-r*(j+1)^2
  let Y := 1+k*(2*j+1)-r*j*(j+1)
  apply positive_form A Y C _ (by dsimp [A,C,Y]; grind) hA hC
  · dsimp [A,C,Y]; grind
  · have he : r = 2*(r/2) := by omega
    have h1 : A=1+2*(k*j-(r/2)*j^2) := by dsimp [A]; grind
    have h2 : C=1+2*(k*(j+1)-(r/2)*(j+1)^2) := by dsimp [C]; grind
    omega

theorem middle_remainders (k r : Int) (hk : 1 ≤ k) (hp : r%2=0)
    (hl : k+1 ≤ r) (hr : 9*r ≤ 12*k+4) : Represented (k^2+r) := by
  apply consecutive_shears k r 1 (by omega) hp <;> grind

/-- A primitive column of an integral matrix with determinant ±1. -/
def PrimitiveColumn (a b : Int) : Prop := ∃ u v : Int, u*a+v*b=1

private theorem norm_max_sq (a : Int) : (max a (-a))^2=a^2 := by grind

private theorem orient_column {a b : Int} (h : PrimitiveColumn a b) :
    PrimitiveColumn (max a (-a)) (max b (-b)) := by
  obtain ⟨u,v,hu⟩ := h
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · exact ⟨u,v,by grind⟩
  · exact ⟨u,-v,by grind⟩
  · exact ⟨-u,v,by grind⟩
  · exact ⟨-u,-v,by grind⟩

private theorem first_column_descent (k A : Int) (hk : 2 ≤ k)
    (hA : -2*k ≤ A ∧ A ≤ 2*k) (hodd : A%2=1) :
    ∀ t : Nat, ∀ a b : Int, 0 ≤ a → 0 ≤ b → b=(t : Int) →
    PrimitiveColumn a b → A=a^2-(k^2+2)*b^2 → A=1 ∨ A=2*k-1 := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro a b ha hb ht hprim hn
    by_cases hz : b=0
    · obtain ⟨u,v,hu⟩ := hprim
      have he : u*a=1 := by grind
      have hu0 : 0 < u := by
        by_cases hh : 0 < u
        · exact hh
        · have := Int.mul_nonneg (show 0 ≤ -u by omega) ha
          grind
      have := Int.mul_nonneg (show 0 ≤ u-1 by omega) ha
      have ha1 : a=1 := by
        by_cases hh : a=0
        · grind
        · grind
      grind
    let h := a-k*b
    have hb1 : 1 ≤ b := by omega
    have hkb := Int.mul_nonneg (show 0 ≤ k by omega) hb
    have hhpos : 1 ≤ h := by
      by_cases hh : h=0
      · have he : A= -2*b^2 := by dsimp [h] at *; grind
        omega
      by_cases hpos : 1 ≤ h
      · exact hpos
      have hsq := Int.mul_nonneg (show 0 ≤ k*b-1-a by dsimp [h] at *; omega)
        (show 0 ≤ k*b-1+a by dsimp [h] at *; omega)
      have hkbb := Int.mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ b-1 by omega)
      have hbb := Int.mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ b+1 by omega)
      grind
    let b' := (k^2+1)*b-k*a
    let a' := (k^2+1)*a-k*(k^2+2)*b
    by_cases smaller : max b' (-b') < b
    · obtain ⟨u,v,hu⟩ := hprim
      have hnew : PrimitiveColumn a' b' := by
        refine ⟨u*(k^2+1)+v*k,u*k*(k^2+2)+v*(k^2+1),?_⟩
        dsimp [a',b']; grind
      let B := max b' (-b')
      have hB : 0 ≤ B := by dsimp [B]; omega
      have ht' : B.toNat < t := by omega
      apply ih B.toNat ht' (max a' (-a')) B (by omega) hB (by omega) (orient_column hnew)
      have ha' := norm_max_sq a'
      have hb' : B^2=b'^2 := norm_max_sq b'
      rw [ha',hb']
      dsimp [a',b']
      grind
    · have hkh := Int.mul_pos (show 0 < k by omega) (show 0 < h by omega)
      have hred : 2*b ≤ k*h := by
        have he : b'=b-k*h := by dsimp [b',h]; grind
        omega
      have he : A=2*b*(k*h-b)+h^2 := by dsimp [h]; grind
      have he2 := Int.mul_nonneg hb (show 0 ≤ k*h-2*b by omega)
      have kh1 := Int.mul_nonneg (show 0 ≤ k by omega) (show 0 ≤ h-1 by omega)
      have he3 := Int.mul_nonneg hb (show 0 ≤ k*h-k by grind)
      have hs1 := Int.mul_nonneg (show 0 ≤ h-1 by omega) (show 0 ≤ h+1 by omega)
      have hb_eq : b=1 := by
        by_cases hh : b=1
        · exact hh
        · have := Int.mul_nonneg (show 0 ≤ b-2 by omega) (show 0 ≤ k by omega)
          grind
      have hh_eq : h=1 := by
        by_cases hh : h=1
        · exact hh
        · have := Int.mul_nonneg (show 0 ≤ h-2 by omega) (show 0 ≤ k by omega)
          grind
      grind

theorem small_odd_principal_norm (k a b : Int) (hk : 2 ≤ k)
    (hp : PrimitiveColumn a b) (A : Int) (h : A=a^2-(k^2+2)*b^2)
    (hb : -2*k ≤ A ∧ A ≤ 2*k) (ho : A%2=1) : A=1 ∨ A=2*k-1 := by
  let B := max b (-b)
  have hB : 0 ≤ B := by dsimp [B]; omega
  apply first_column_descent k A hk hb ho B.toNat (max a (-a)) B
    (by omega) hB (by omega) (orient_column hp)
  have h1 : (max a (-a))^2=a^2 := by grind
  have h2 : B^2=b^2 := by dsimp [B]; grind
  rw [h1,h2]
  exact h

private theorem sq_mod_four (a : Int) : a^2%4=0 ∨ a^2%4=1 := by
  have he : a^2=a*a := by grind
  rw [he,Int.mul_emod]
  have hh : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
  rcases hh with g|g|g|g <;> rw [g] <;> decide

/-- No bounded point of k²+2 can have its first diagonal coefficient
equal, up to sign, to a value on a primitive column of the principal form. -/
theorem principal_obstruction (k x y z a b : Int) (hk : 2 ≤ k)
    (he : k^2+2=x^2+y^2-z^2)
    (hm : max (max (x^2) (y^2)) (z^2) ≤ k^2+2)
    (hp : PrimitiveColumn a b) :
    x+z ≠ a^2-(k^2+2)*b^2 ∧ x+z ≠ -(a^2-(k^2+2)*b^2) := by
  have sx := sq_mod_four x
  have sy := sq_mod_four y
  have sz := sq_mod_four z
  have sk := sq_mod_four k
  have nx : x^2 ≠ k^2 := by omega
  have ny : y^2 ≠ k^2 := by omega
  have bound (w : Int) (hw : w^2 ≤ k^2+2) (hn : w^2 ≠ k^2) :
      -(k-1) ≤ w ∧ w ≤ k-1 := by
    have hab := norm_max_sq w
    have hle : max w (-w) ≤ k := of_sq_lt (by omega) (by omega) (by grind)
    by_cases hh : max w (-w) = k
    · grind
    · omega
  have hx := bound x (by omega) nx
  have hy := bound y (by omega) ny
  have hzsq : z^2 ≤ (k-1)^2 := by
    have := square_le hx.1 hx.2
    omega
  have hz : -(k-1) ≤ z ∧ z ≤ k-1 := by
    have hh := of_sq_le (by omega : 0 ≤ k-1) hzsq
    have hh' := of_sq_le (a := -z) (by omega : 0 ≤ k-1) (by grind)
    omega
  have hy2 := square_le hy.1 hy.2
  have hodd : (x+z)%2=1 := by
    have := mod_sq x
    have := mod_sq z
    omega
  let A := a^2-(k^2+2)*b^2
  have ex (h : x+z=A ∨ x+z= -A) : False := by
    have hc := small_odd_principal_norm k a b hk hp A rfl (by omega) (by omega)
    have hl : x+z=1 ∨ x+z= -1 := by omega
    have hh : x^2-z^2=(x+z)*(x-z) := by grind
    rcases hl with e|e <;> rw [e] at hh <;> grind
  exact ⟨fun h => ex (Or.inl h),fun h => ex (Or.inr h)⟩

/-- On the thin family d=k²+2 the second-square construction covers every
k except possibly those for which 2k+1 is prime. -/
theorem offset_two_composite (k : Int) (hk : 4 ≤ k) (hc : Composite (2*k+1)) :
    Represented (k^2+2) := by
  have he : k^2+2-(k-1)^2=2*k+1 := by grind
  apply second_square (k^2+2) k hk (by omega) (by grind) (by omega)
  rwa [he]

theorem nonprincipal_example : Represented 443 := by
  exact ⟨12,18,5,by decide,by decide⟩

#print axioms offset_two_composite
#print axioms nonprincipal_example
#print axioms principal_obstruction
#print axioms consecutive_shears
#print axioms middle_remainders
#print axioms small_odd_principal_norm

/-- A root in an open half-period gives a bounded point. -/
theorem wide_window (d k u x : Int) (lo : k^2 < d) (hi : d < (k+1)^2)
    (hu : 3 ≤ u) (hk : 2*u ≤ k) (hl : k-u+2 ≤ x) (hx : x ≤ k)
    (odd : u%2=1) (par : x%2 ≠ d%2) (root : u ∣ d-x^2) : Represented d := by
  obtain ⟨v,hv⟩ := root
  have h1 := Int.mul_nonneg (show 0 ≤ k-x by omega) (show 0 ≤ k+x by omega)
  have h2 := Int.mul_nonneg (show 0 ≤ x-(k-u+2) by omega) (show 0 ≤ x+(k-u+2) by omega)
  have h3 : u*v ≤ u*(2*k-u) := by grind
  have h4 : v ≤ 2*k-u := by
    by_cases h : v ≤ 2*k-u
    · exact h
    have := Int.mul_pos (show 0 < u by omega) (show 0 < v-(2*k-u) by omega)
    grind
  have h5 : 0 < v := by
    by_cases h : 0 < v
    · exact h
    have := Int.mul_nonneg (show 0 ≤ u by omega) (show 0 ≤ -v by omega)
    grind
  have h6 : v%2=1 := by
    have hm : (u*v)%2=v%2 := by rw [Int.mul_emod,odd]; omega
    have := mod_sq x
    omega
  apply (factor_criterion d k (by omega) (by omega) hi).mpr
  by_cases h : u ≤ v
  · exact ⟨x,u,v,by omega,hx,by omega,h,by omega,by omega,by omega⟩
  · exact ⟨x,v,u,by omega,hx,by omega,by omega,by omega,by omega,by grind⟩

theorem window_examples : Represented 443 ∧ Represented 271803 := by
  constructor
  · apply wide_window 443 21 7 18 <;> decide
  · apply wide_window 271803 521 7 518 <;> decide

/-- On the integer lattice the half-period has exactly the desired endpoints. -/
theorem half_period_window (k u x : Int) :
    (-u < 2*x-(2*k+2-u) ∧ 2*x-(2*k+2-u) < u) ↔
    (k-u+2 ≤ x ∧ x ≤ k) := by omega

#print axioms wide_window
#print axioms window_examples
#print axioms half_period_window

theorem geometric_window (d k u x : Int) (lo : k^2 < d) (hi : d < (k+1)^2)
    (hu : 0 < u) (hx0 : 0 ≤ x) (hx : x ≤ k)
    (left : -(u-k-1) ≤ x) (right : u-k-1 ≤ x)
    (odd : u%2=1) (par : x%2 ≠ d%2) (root : u ∣ d-x^2) : Represented d := by
  obtain ⟨v,hv⟩ := root
  have h1 := square_le (a := x) (k := k) (by omega) hx
  have h2 := square_le (a := u-k-1) (k := x) (by omega) right
  have h5 : 0 < v := by
    by_cases hh : 0 < v
    · exact hh
    have := Int.mul_nonneg (show 0 ≤ u by omega) (show 0 ≤ -v by omega)
    grind
  have h6 : v%2=1 := by
    have hm : (u*v)%2=v%2 := by rw [Int.mul_emod,odd]; omega
    have := mod_sq x
    omega
  have hs : u+v ≤ 2*k := by
    by_cases hh : u+v ≤ 2*k
    · exact hh
    have := Int.mul_nonneg (show 0 ≤ u by omega) (show 0 ≤ v-(2*k+2-u) by omega)
    grind
  apply (factor_criterion d k (by omega) (by omega) hi).mpr
  by_cases h : u ≤ v
  · exact ⟨x,u,v,hx0,hx,by omega,h,by omega,hs,by omega⟩
  · exact ⟨x,v,u,hx0,hx,by omega,by omega,by omega,by omega,by grind⟩

theorem geometric_window_iff (d k : Int) (hk : 0 ≤ k) (lo : k^2 < d)
    (hi : d < (k+1)^2) (hard : d%4=2 ∨ d%4=3) :
    Represented d ↔ ∃ u x : Int, 1 ≤ u ∧ u ≤ k ∧ k+1-u ≤ x ∧ x ≤ k ∧
      u%2=1 ∧ x%2 ≠ d%2 ∧ u ∣ d-x^2 := by
  constructor
  · intro h
    obtain ⟨x,u,v,hx0,hx,hu,huv,hp,hs,he⟩ :=
      (factor_criterion d k hk (by omega) hi).mp h
    have odd : u%2=1 := by
      by_cases hh : u%2=1
      · exact hh
      have h1 : u=2*(u/2) := by omega
      have h2 : v=2*(v/2) := by omega
      have h3 : u*v=4*((u/2)*(v/2)) := by grind
      have := sq_mod_four x
      omega
    have hpar : x%2 ≠ d%2 := by
      have hm : (u*v)%2=1 := by rw [Int.mul_emod,odd,← hp,odd]; decide
      have := mod_sq x
      omega
    have hs1 := square_le (a := u+v) (k := 2*k) (by omega) hs
    have hsq : (v-u)^2 ≤ (2*x)^2 := by grind
    have hz := of_sq_le (a := v-u) (b := 2*x) (by omega) hsq
    have hprod := Int.mul_nonneg hu (show 0 ≤ 2*x+u-v by omega)
    have lower : k+1-u ≤ x := by
      by_cases hh : k+1-u ≤ x
      · exact hh
      have := square_le (a := x+u) (k := k) (by omega) (by omega)
      grind
    exact ⟨u,x,by omega,by omega,lower,hx,odd,hpar,⟨v,by omega⟩⟩
  · rintro ⟨u,x,hu,huk,hlo,hx,odd,par,root⟩
    exact geometric_window d k u x lo hi hu (by omega) hx (by omega) (by omega) odd par root

theorem aligned_divisor_window (d k u t : Int) (lo : k^2 < d) (hi : d < (k+1)^2)
    (hu : 3 ≤ u) (hk : u ≤ k+1) (odd : u%2=1) (align : u ∣ k+1)
    (ht : 1 ≤ t ∧ t < u) (root : u ∣ d-t^2) : Represented d := by
  obtain ⟨l,hl⟩ := align
  obtain ⟨q,hq⟩ := root
  by_cases hh : (k+1-t)%2 ≠ d%2
  · apply geometric_window d k u (k+1-t) lo hi (by omega) (by omega) (by omega)
      (by omega) (by omega) odd hh
    refine ⟨q-l*(u*l-2*t),?_⟩
    grind
  · apply geometric_window d k u (k+1-u+t) lo hi (by omega) (by omega) (by omega)
      (by omega) (by omega) odd (by omega)
    refine ⟨q-(l-1)*(u*(l-1)+2*t),?_⟩
    grind

#print axioms geometric_window
#print axioms geometric_window_iff
#print axioms aligned_divisor_window

private theorem fifteen_table : ∀ K D : Fin 30,
    (D.val%15=1 ∨ D.val%15=4) → ∃ J : Fin 14,
      ((K.val : Int)-J.val)^2%15=D.val%15 ∧
      ((K.val : Int)-J.val)%2 ≠ (D.val : Int)%2 := by decide

theorem fifteen_window (d k : Int) (hk : 30 ≤ k) (lo : k^2 < d) (hi : d < (k+1)^2)
    (split : d%15=1 ∨ d%15=4) : Represented d := by
  let K : Fin 30 := ⟨(k%30).toNat,by omega⟩
  let D : Fin 30 := ⟨(d%30).toNat,by omega⟩
  have hK : (K.val : Int)=k%30 := by dsimp [K]; omega
  have hD : (D.val : Int)=d%30 := by dsimp [D]; omega
  obtain ⟨j,hj,hp⟩ := fifteen_table K D (by omega)
  let x := k-(j.val : Int)
  have hx : 0 ≤ (j.val : Int) ∧ (j.val : Int) ≤ 13 := by omega
  apply wide_window d k 15 x lo hi (by decide) hk (by dsimp [x]; omega)
    (by dsimp [x]; omega) (by decide) (by dsimp [x]; omega)
  have e : x=((K.val : Int)-j.val)+30*(k/30) := by dsimp [x]; omega
  have e2 : x^2=((K.val : Int)-j.val)^2+15*(4*(k/30)*((K.val : Int)-j.val)+60*(k/30)^2) := by grind
  exact ⟨(d-x^2)/15,by omega⟩

#print axioms fifteen_window

/-- Four CRT sign choices cover every possible position of the half-window.
The two even increments are measured modulo 2u, in increasing order. -/
theorem four_root_window (d k u r a b : Int) (lo : k^2 < d) (hi : d < (k+1)^2)
    (hu : 3 ≤ u) (hk : 2*u ≤ k) (odd : u%2=1)
    (hab : a ≤ b) (hb : b < u) (span : u < a+b)
    (roots : ∀ e : Int, e=0 ∨ e=a ∨ e=b ∨ e=a+b →
      u ∣ d-(r+e)^2 ∧ (r+e)%2 ≠ d%2) : Represented d := by
  let t := (k-r)%(2*u)
  have ht : 0 ≤ t ∧ t < 2*u :=
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  have pick : ∃ e : Int, (e=0 ∨ e=a ∨ e=b ∨ e=a+b) ∧ 0 ≤ t-e ∧ t-e ≤ u-2 := by
    by_cases h : t < a
    · exact ⟨0,Or.inl rfl,by omega,by omega⟩
    by_cases h' : t < b
    · exact ⟨a,Or.inr (Or.inl rfl),by omega,by omega⟩
    by_cases h'' : t < a+b
    · exact ⟨b,by omega,by omega,by omega⟩
    · exact ⟨a+b,by omega,by omega,by omega⟩
  obtain ⟨e,hchoice,hl,hr⟩ := pick
  obtain ⟨⟨v,hv⟩,hp⟩ := roots e hchoice
  let q := (k-r)/(2*u)
  have hq : t+2*u*q=k-r := Int.emod_add_mul_ediv _ _
  let x := k-(t-e)
  have he : x=r+e+2*u*q := by dsimp [x]; omega
  have he' : x=r+e+2*(u*q) := by grind
  apply wide_window d k u x lo hi hu hk (by dsimp [x]; omega) (by dsimp [x]; omega)
    odd (by omega)
  exact ⟨v-4*q*(r+e+u*q),by grind⟩

#print axioms four_root_window

/-- A root near the top modulus needs no angular information if the least
residue cannot be the square of an integer in the omitted short interval. -/
theorem near_top_root (d k u t : Int) (lo : k^2 < d) (hi : d < (k+1)^2)
    (hu : 0 < u) (hk : u ≤ k+1) (odd : u%2=1)
    (ht : 1 ≤ t ∧ t < u) (root : u ∣ d-t^2)
    (gap : ∀ w : Int, 1 ≤ w → w < k+1-u → ¬ u ∣ d-w^2) : Represented d := by
  have hit (x : Int) (hxl : 1 ≤ x) (hxh : x < u)
      (par : x%2 ≠ d%2) (hxroot : u ∣ d-x^2) : Represented d := by
    have hl : k+1-u ≤ x := by
      by_cases h : k+1-u ≤ x
      · exact h
      · exact False.elim (gap x hxl (by omega) hxroot)
    exact geometric_window d k u x lo hi hu (by omega) (by omega) (by omega) (by omega)
      odd par hxroot
  by_cases h : t%2 ≠ d%2
  · exact hit t ht.1 ht.2 h root
  · apply hit (u-t) (by omega) (by omega) (by omega)
    obtain ⟨v,hv⟩ := root
    exact ⟨v-u+2*t,by grind⟩

theorem top_modulus (d k u t : Int) (lo : k^2 < d) (hi : d < (k+1)^2)
    (hu : 0 < u) (pos : u=k ∨ u=k+1) (odd : u%2=1)
    (ht : 1 ≤ t ∧ t < u) (root : u ∣ d-t^2) : Represented d :=
  near_top_root d k u t lo hi hu (by omega) odd ht root (fun _ _ _ => by omega)

#print axioms near_top_root
#print axioms top_modulus

/-- Exact remaining arithmetic hitting statement, with no positivity-of-sums assumption. -/
def WindowStatement : Prop := ∃ D : Nat, ∀ d : Nat, D ≤ d → SquarefreeNat d →
    ∀ k : Int, 0 ≤ k → k^2 < (d : Int) → (d : Int) < (k+1)^2 →
    ((d : Int)-k^2)%4=2 →
    ∃ u x : Int, 1 ≤ u ∧ u ≤ k ∧ k+1-u ≤ x ∧ x ≤ k ∧
      u%2=1 ∧ x%2 ≠ (d : Int)%2 ∧ u ∣ (d : Int)-x^2

theorem statement_iff_window : Statement ↔ WindowStatement := by
  rw [statement_iff_squarefree]
  constructor
  · rintro ⟨D,H⟩
    refine ⟨D,fun d hd hf k hk lo hi hrem => ?_⟩
    have := sq_mod_four k
    exact (geometric_window_iff d k hk lo hi (by omega)).mp (H d hd hf)
  · rintro ⟨D,H⟩
    refine ⟨max D 4,fun d hd hf => ?_⟩
    obtain ⟨k,hk,lo,hi⟩ := isqrt_bounds (d : Int) (by omega)
    have hk2 : 2 ≤ k := root_lower hk hi (by change 4 ≤ (d : Int); omega)
    by_cases hard : ((d : Int)-k^2)%4=2
    · have lt : k^2 < (d : Int) := by omega
      have := sq_mod_four k
      exact (geometric_window_iff d k hk lt hi (by omega)).mpr
        (H d (by omega) hf k hk lt hi hard)
    · exact floor_construction d k hk2 lo hi (by omega)

#print axioms statement_iff_window

private theorem collision (N m : Nat) (h : m < N) (f : Nat → Nat)
    (hf : ∀ i, i<N → f i<m) : ∃ i j, i<N ∧ j<N ∧ i≠j ∧ f i=f j := by
  apply Classical.byContradiction
  intro no
  have nd : ((List.range N).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_range (n := N)).imp_of_mem (fun hi hj hne he =>
      no ⟨_,_,List.mem_range.mp hi,List.mem_range.mp hj,hne,he⟩)
  have sub : (List.range N).map f ⊆ List.range m := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (hf i (List.mem_range.mp hi))
  have := nd.length_le_of_subset sub
  simp at this
  omega

private theorem box_relation (d k r : Int) (hd : 0<d) (hk : 0≤k) (hi : d<(k+1)^2) :
    ∃ a b : Int, (-k≤a ∧ a≤k) ∧ (-k≤b ∧ b≤k) ∧ (a≠0 ∨ b≠0) ∧ d ∣ a-r*b := by
  let base := k+1
  let X (i : Nat) := (i : Int)%base
  let Y (i : Nat) := (i : Int)/base
  let f (i : Nat) := ((X i-r*Y i)%d).toNat
  have bpos : 0<base := by dsimp [base]; omega
  have bounds (i : Nat) (h : i<(base^2).toNat) :
      0≤X i ∧ X i≤k ∧ 0≤Y i ∧ Y i≤k := by
    have h1 := Int.emod_nonneg (i : Int) (by omega : base≠0)
    have h2 := Int.emod_lt_of_pos (i : Int) bpos
    have h3 := Int.ediv_nonneg (Int.natCast_nonneg i) (by omega : 0≤base)
    have h4 := Int.emod_add_mul_ediv (i : Int) base
    have h5 : (i : Int)<base^2 := by omega
    by_cases hy : Y i≤k
    · dsimp [X,Y,base] at *; omega
    · have h6 := Int.mul_nonneg (show 0≤base by omega)
          (show 0≤Y i-base by dsimp [base]; omega)
      dsimp [X,Y] at *
      grind
  obtain ⟨i,j,hi',hj',hne,he⟩ := collision (base^2).toNat d.toNat
    (by dsimp [base]; omega) f (fun i _ => by
      have := Int.emod_lt_of_pos (X i-r*Y i) hd
      dsimp [f]; omega)
  have h1 := bounds i hi'
  have h2 := bounds j hj'
  refine ⟨X i-X j,Y i-Y j,by omega,by omega,?_,?_⟩
  · have h3 := Int.emod_add_mul_ediv (i : Int) base
    have h4 := Int.emod_add_mul_ediv (j : Int) base
    dsimp [X,Y] at *
    grind
  · have h3 := Int.emod_nonneg (X i-r*Y i) (by omega : d≠0)
    have h4 := Int.emod_nonneg (X j-r*Y j) (by omega : d≠0)
    have eq : (X i-r*Y i)%d=(X j-r*Y j)%d := by dsimp [f] at he; omega
    obtain ⟨s,hs⟩ := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
    exact ⟨s,by grind⟩

private theorem two_anisotropic (a b : Int) (h : a^2=2*b^2) : a=0 ∧ b=0 := by
  suffices aux : ∀ n : Nat, ∀ x y : Int, (max x (-x)).toNat=n →
      x^2=2*y^2 → x=0 ∧ y=0 by exact aux _ a b rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y hn he
    by_cases hx : x=0
    · subst x
      have h0 : y*y=0 := by grind
      have := Int.mul_eq_zero.mp h0
      omega
    have par (i j : Int) (hij : i^2=2*j^2) : i=2*(i/2) := by
      have e : i^2=i*i := by grind
      have h0 : i^2%2=0 := by omega
      rw [e,Int.mul_emod] at h0
      by_cases hh : i%2=0
      · omega
      have : i%2=1 := by omega
      rw [this] at h0
      omega
    have ex := par x y he
    have ey := par y (x/2) (by grind)
    have hlt : (max (x/2) (-(x/2))).toNat<n := by omega
    have := ih _ hlt (x/2) (y/2) rfl (by grind)
    omega

/-- The difference of two grid points has binary norm divisible by d. -/
private theorem small_norm (d k r c : Int) (hk : 0≤k) (lo : k^2<d)
    (hi : d<(k+1)^2) (hr : d ∣ r^2-c) :
    ∃ a b w : Int, a^2<d ∧ b^2<d ∧ (a≠0 ∨ b≠0) ∧ a^2-c*b^2=d*w := by
  have hd : 0<d := by
    have := Int.mul_nonneg hk hk
    grind
  obtain ⟨x,y,hx,hy,hn,⟨v,hv⟩⟩ := box_relation d k r hd hk hi
  obtain ⟨t,ht⟩ := hr
  have h1 := square_le hx.1 hx.2
  have h2 := square_le hy.1 hy.2
  exact ⟨x,y,v*(x+r*y)+t*y^2,by omega,by omega,hn,by grind⟩

private theorem sq_nonneg' (a : Int) : 0≤a^2 := by
  by_cases h : 0≤a
  · have := Int.mul_nonneg h h
    grind
  · have := Int.mul_nonneg (show 0≤ -a by omega) (show 0≤ -a by omega)
    grind

private theorem sq_pos' {a : Int} (h : a ≠ 0) : 0<a^2 := by
  by_cases hh : a>0
  · have := Int.mul_pos hh hh
    grind
  · have := Int.mul_pos (show 0< -a by omega) (show 0< -a by omega)
    grind

def BoundedDiagonal (d : Int) : Prop :=
  ∃ b a : Int, d=2*b^2-a^2 ∧ b^2≤d ∧ a^2≤d

theorem BoundedDiagonal.represented {d : Int} (h : BoundedDiagonal d) : Represented d := by
  obtain ⟨b,a,he,hb,ha⟩ := h
  exact ⟨b,b,a,by grind,by omega⟩

theorem diagonal_of_root_two (d r : Int) (hd : 0<d) (hr : d ∣ r^2-2) :
    BoundedDiagonal d := by
  obtain ⟨k,hk,lo,hi⟩ := isqrt_bounds d (by omega)
  by_cases eq : k^2=d
  · exact ⟨k,k,by grind,by omega,by omega⟩
  obtain ⟨a,b,w,ha,hb,hn,h⟩ := small_norm d k r 2 hk (by omega) hi hr
  have h1 := sq_nonneg' a
  have h2 := sq_nonneg' b
  have bound : -2<w ∧ w<1 := by
    by_cases hlow : -2<w
    · by_cases hhi : w<1
      · omega
      · have := Int.mul_nonneg (show 0≤d by omega) (show 0≤w-1 by omega)
        grind
    · have := Int.mul_nonneg (show 0≤d by omega) (show 0≤ -2-w by omega)
      grind
  have hw : w≠0 := by
    intro hz
    have := two_anisotropic a b (by grind)
    omega
  have he : w= -1 := by omega
  exact ⟨b,a,by grind,by omega,by omega⟩

theorem binary_sum_of_negative_root (d r c : Int) (hd : 0<d) (hc : c=1 ∨ c=2)
    (hr : d ∣ r^2+c) : ∃ a b : Int, d=a^2+c*b^2 := by
  obtain ⟨k,hk,lo,hi⟩ := isqrt_bounds d (by omega)
  by_cases eq : k^2=d
  · exact ⟨k,0,by grind⟩
  obtain ⟨a,b,w,ha,hb,hn,h⟩ := small_norm d k r (-c) hk (by omega) hi (by simpa using hr)
  have h1 := sq_nonneg' a
  have h2 := sq_nonneg' b
  have hpos : 0 < a^2+c*b^2 := by
    rcases hn with hn|hn
    · have := sq_pos' hn
      grind
    · have := sq_pos' hn
      grind
  have bound : 1≤w ∧ w≤c := by
    by_cases hl : 1≤w
    · by_cases hh : w≤c
      · omega
      · have := Int.mul_nonneg (show 0≤d by omega) (show 0≤w-(c+1) by omega)
        grind
    · have := Int.mul_nonneg (show 0≤d by omega) (show 0≤ -w by omega)
      grind
  by_cases hw : w=1
  · exact ⟨a,b,by grind⟩
  have hc2 : c=2 := by omega
  have hw2 : w=2 := by omega
  have := mod_sq a
  have he : a=2*(a/2) := by subst c w; omega
  exact ⟨b,a/2,by grind⟩

private theorem prime_cancel' {p a b : Int} (hp : Prime p) (ha : ¬ p ∣ a)
    (hab : p ∣ a*b) : p ∣ b := by
  obtain ⟨hpos,hir⟩ := hp
  have hg : 0<Int.gcd p a := Int.gcd_pos_of_ne_zero_left a (by omega)
  obtain ⟨q,hq⟩ := Int.gcd_dvd_left p a
  have hg1 : (Int.gcd p a : Int)=1 := by
    by_cases he : (Int.gcd p a : Int)=1
    · exact he
    by_cases hq1 : 1<q
    · exact False.elim (hir ⟨_,q,by omega,by omega,hq⟩)
    have hq0 : 0<q := by
      by_cases h : 0<q
      · exact h
      have := Int.mul_nonneg (show 0≤(Int.gcd p a : Int) by omega) (show 0≤ -q by omega)
      grind
    have eq : (Int.gcd p a : Int)=p := by grind
    have hh := Int.gcd_dvd_right p a
    rw [eq] at hh
    exact False.elim (ha hh)
  have h := Int.dvd_gcd_mul_iff_dvd_mul.mpr hab
  simpa [hg1] using h

private theorem not_dvd_small {p z : Int} (hp : 0<p) (h : -p<z ∧ z<p) (hz : z≠0) :
    ¬p ∣ z := by
  rintro ⟨v,hv⟩
  by_cases hh : 0<v
  · have := Int.mul_nonneg (show 0≤p by omega) (show 0≤v-1 by omega)
    grind
  · by_cases h0 : v=0
    · grind
    · have := Int.mul_nonneg (show 0≤p by omega) (show 0≤ -v-1 by omega)
      grind

private theorem mod_surject {p : Int} (hp : 0<p) (F : Int → Int)
    (inj : ∀ i j : Int, 0≤i → i<p → 0≤j → j<p → p ∣ F i-F j → i=j)
    (v : Int) : ∃ i : Int, 0≤i ∧ i<p ∧ p ∣ F i-v := by
  let f (i : Nat) := ((if (i : Int)<p then F (i : Int) else v)%p).toNat
  obtain ⟨i,j,hi,hj,hne,h⟩ := collision (p.toNat+1) p.toNat (by omega) f (fun i _ => by
    have := Int.emod_lt_of_pos (if (i : Int)<p then F (i : Int) else v) hp
    dsimp [f]; omega)
  have eq : (if (i : Int)<p then F (i : Int) else v)%p =
      (if (j : Int)<p then F (j : Int) else v)%p := by
    have h0 (w : Int) := Int.emod_nonneg w (show p≠0 by omega)
    have := h0 (if (i : Int)<p then F (i : Int) else v)
    have := h0 (if (j : Int)<p then F (j : Int) else v)
    dsimp [f] at h; omega
  have dvd_of_eq {x y : Int} (e : x%p=y%p) : p ∣ x-y :=
    Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)
  by_cases h1 : (i : Int)<p <;> by_cases h2 : (j : Int)<p <;> simp [h1,h2] at eq
  · have := inj i j (by omega) h1 (by omega) h2 (dvd_of_eq eq)
    omega
  · exact ⟨i,by omega,h1,dvd_of_eq eq⟩
  · exact ⟨j,by omega,h2,dvd_of_eq eq.symm⟩
  · omega

private theorem prime_inverse {p a : Int} (hp : Prime p) (ha : ¬p ∣ a) :
    ∃ b : Int, p ∣ a*b-1 := by
  have hpos := hp.1
  obtain ⟨b,_,_,h⟩ := mod_surject (p := p) (by omega) (fun i => a*i) (by
    intro i j hi hi' hj hj' h
    have he : p ∣ a*(i-j) := by simpa [Int.mul_sub] using h
    have hd := prime_cancel' hp ha he
    by_cases eq : i=j
    · exact eq
    · exact False.elim (not_dvd_small (by omega) (by omega) (by omega) hd)) 1
  exact ⟨b,h⟩

private theorem signed_sq_inj {p : Int} (hp : Prime p) (hn : ¬ ∃ r : Int, p ∣ r^2+1)
    {a b : Int} (ha : -p<2*a ∧ 2*a<p) (hb : -p<2*b ∧ 2*b<p)
    (hd : p ∣ (if 0≤a then a^2 else -a^2)-(if 0≤b then b^2 else -b^2)) : a=b := by
  have hpos := hp.1
  have same (h : p ∣ a^2-b^2) : a=b ∨ a= -b := by
    have hm : p ∣ (a-b)*(a+b) := by
      have e : (a-b)*(a+b)=a^2-b^2 := by grind
      rwa [e]
    by_cases h0 : a=b
    · exact Or.inl h0
    by_cases h1 : a= -b
    · exact Or.inr h1
    have n0 : ¬p ∣ a-b := not_dvd_small (by omega) (by omega) (by omega)
    have n1 : ¬p ∣ a+b := not_dvd_small (by omega) (by omega) (by omega)
    exact False.elim (n1 (prime_cancel' hp n0 hm))
  have opp (x y : Int) (hy : -p<y ∧ y<0) (h : p ∣ x^2+y^2) : False := by
    obtain ⟨v,⟨s,hs⟩⟩ := prime_inverse hp (not_dvd_small (by omega) (by omega) (by omega : y≠0))
    obtain ⟨u,hu⟩ := h
    apply hn
    refine ⟨x*v,u*v^2-s*(y*v+1),?_⟩
    have ee : (y*v)^2-1=p*s*(y*v+1) := by grind
    have e2 : (x^2+y^2)*v^2=p*u*v^2 := by rw [hu]
    grind
  obtain ⟨t,ht⟩ := hd
  by_cases h1 : 0≤a <;> by_cases h2 : 0≤b <;> simp [h1,h2] at ht
  · have := same ⟨t,by grind⟩; omega
  · exact False.elim (opp a b (by omega) ⟨t,by grind⟩)
  · exact False.elim (opp b a (by omega) ⟨-t,by grind⟩)
  · have := same ⟨-t,by grind⟩; omega

private theorem sq_mod_eight (x : Int) : x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4 := by
  have eq : x^2=x*x := by grind
  rw [eq,Int.mul_emod]
  have hh : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 := by omega
  rcases hh with h|h|h|h|h|h|h|h <;> rw [h] <;> decide

private theorem prime_root_choice (p : Int) (hp : Prime p) (hodd : p%2=1)
    (neg : ¬∃ r : Int, p ∣ r^2+1) :
    (∃ r : Int, p ∣ r^2-2) ∨ (∃ r : Int, p ∣ r^2+2) := by
  have hpos := hp.1
  let F (i : Int) := if 0≤i-p/2 then (i-p/2)^2 else -(i-p/2)^2
  obtain ⟨i,_,_,hr⟩ := mod_surject (p := p) (by omega) F (by
    intro i j hi hi' hj hj' hh
    have := signed_sq_inj hp neg (a := i-p/2) (b := j-p/2)
      (by omega) (by omega) hh
    omega) 2
  obtain ⟨t,ht⟩ := hr
  by_cases h : 0≤i-p/2
  · exact Or.inl ⟨i-p/2,t,by simpa only [F,if_pos h] using ht⟩
  · refine Or.inr ⟨i-p/2,-t,?_⟩
    simp only [F,if_neg h] at ht
    grind

private theorem no_negative_one {d : Int} (hd : 0<d) (h3 : d%4=3) :
    ¬∃ r : Int, d ∣ r^2+1 := by
  rintro ⟨r,hr⟩
  obtain ⟨a,b,he⟩ := binary_sum_of_negative_root d r 1 hd (by decide) hr
  have := sq_mod_four a
  have := sq_mod_four b
  omega

theorem prime_seven_mod_eight (p : Int) (hp : Prime p) (h7 : p%8=7) : BoundedDiagonal p := by
  have hpos := hp.1
  rcases prime_root_choice p hp (by omega) (no_negative_one (by omega) (by omega)) with ⟨r,hr⟩|⟨r,hr⟩
  · exact diagonal_of_root_two p r (by omega) hr
  · obtain ⟨a,b,he⟩ := binary_sum_of_negative_root p r 2 (by omega) (by decide) hr
    have := sq_mod_eight a
    have := sq_mod_eight b
    omega

theorem prime_three_mod_eight (p : Int) (hp : Prime p) (h3 : p%8=3) :
    (∃ a b : Int, p=a^2+2*b^2) ∧ ¬ BoundedDiagonal p := by
  have hpos := hp.1
  have noDiag : ¬BoundedDiagonal p := by
    rintro ⟨y,z,he,_,_⟩
    have := sq_mod_eight y
    have := sq_mod_eight z
    omega
  refine ⟨?_,noDiag⟩
  rcases prime_root_choice p hp (by omega) (no_negative_one (by omega) (by omega)) with ⟨r,hr⟩|⟨r,hr⟩
  · exact False.elim (noDiag (diagonal_of_root_two p r (by omega) hr))
  · exact binary_sum_of_negative_root p r 2 (by omega) (by decide) hr

theorem primes_outside_three (p : Int) (hp : Prime p) (h : p%8≠3) : Represented p := by
  have hpos := hp.1
  by_cases even : p%2=0
  · by_cases eq : p=2
    · exact eq ▸ (show Represented 2 from ⟨1,1,0,by decide,by decide⟩)
    · exact False.elim (hp.2 ⟨2,p/2,by decide,by omega,by omega⟩)
  by_cases seven : p%8=7
  · exact (prime_seven_mod_eight p hp seven).represented
  · exact partial_result p (by omega) (Or.inr (Or.inl (by omega)))

theorem binary_sector (a b : Int) (ha : 0≤a) (hs : 2*a≤b) :
    Represented (a^2+2*b^2) := by
  have hh := Int.mul_nonneg (by omega : 0≤b) (show 0≤b-2*a by omega)
  have hp := Int.mul_nonneg (by omega : 0≤b) (show 0≤b+2*a by omega)
  have hb := sq_nonneg' b
  refine ⟨a+b,a-b,a,by grind,?_⟩
  have h1 : (a+b)^2≤a^2+2*b^2 := by grind
  have h2 : (a-b)^2≤a^2+2*b^2 := by grind
  omega

#print axioms diagonal_of_root_two
#print axioms binary_sum_of_negative_root
#print axioms prime_seven_mod_eight
#print axioms prime_three_mod_eight
#print axioms primes_outside_three
#print axioms binary_sector

private theorem reduce_diagonal (n : Int) (hn : 0<n) : ∀ t : Nat, ∀ y z : Int,
    0≤y → 0≤z → y=(t : Int) → n=2*y^2-z^2 → BoundedDiagonal n := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro y z hy hz hyt he
    by_cases small : y^2≤n
    · exact ⟨y,z,he,small,by omega⟩
    have h1 : y<z := by
      by_cases h : y<z
      · exact h
      have := square_le (a := z) (k := y) (by omega) (by omega)
      omega
    have h2 : z<2*y := by
      by_cases h : z<2*y
      · exact h
      have := square_le (a := 2*y) (k := z) (by omega) (by omega)
      have := sq_nonneg' y
      grind
    let Y := max (3*y-2*z) (-(3*y-2*z))
    let Z := max (3*z-4*y) (-(3*z-4*y))
    have hy0 : 0≤Y := by dsimp [Y]; omega
    have hylt : Y<y := by dsimp [Y]; omega
    have hY : Y^2=(3*y-2*z)^2 := norm_max_sq _
    have hZ : Z^2=(3*z-4*y)^2 := norm_max_sq _
    exact ih Y.toNat (by omega) Y Z hy0 (by dsimp [Z]; omega) (by omega)
      (by rw [hY,hZ]; grind)

theorem bounded_diagonal_mul {n m : Int} (hn : 0<n) (hm : 0<m)
    (h1 : BoundedDiagonal n) (h2 : BoundedDiagonal m) : BoundedDiagonal (n*m) := by
  obtain ⟨y,z,he,_,_⟩ := h1
  obtain ⟨v,w,hf,_,_⟩ := h2
  let a := z*w+2*y*v
  let b := z*v+y*w
  let Y := max (a+b) (-(a+b))
  let Z := max (a+2*b) (-(a+2*b))
  have hY : Y^2=(a+b)^2 := norm_max_sq _
  have hZ : Z^2=(a+2*b)^2 := norm_max_sq _
  have hy : 0≤Y := by dsimp [Y]; omega
  apply reduce_diagonal (n*m) (Int.mul_pos hn hm) Y.toNat Y Z hy (by dsimp [Z]; omega) (by omega)
  rw [hY,hZ,he,hf]
  dsimp [a,b]; grind

#print axioms bounded_diagonal_mul

theorem squarefree_diagonal_iff (d : Nat) (hd : 0<d) (hf : SquarefreeNat d) :
    BoundedDiagonal (d : Int) ↔ ∃ r : Int, (d : Int) ∣ r^2-2 := by
  constructor
  · rintro ⟨y,z,he,_,_⟩
    let g := Int.gcd y z
    obtain ⟨a,ha⟩ := Int.gcd_dvd_left y z
    obtain ⟨b,hb⟩ := Int.gcd_dvd_right y z
    have fac : (d : Int)=(g : Int)*g*(2*a^2-b^2) := by dsimp [g]; grind
    have hg : g=1 := by
      have hf' := congrArg Int.natAbs fac
      simp only [Int.natAbs_natCast,Int.natAbs_mul] at hf'
      have hle := hf g (2*a^2-b^2).natAbs (by grind)
      by_cases h : g=0
      · simp [h] at fac
        omega
      · omega
    have gg : Int.gcd y z=1 := hg
    have hdg : Int.gcd (d : Int) y=1 := by
      have hm := Int.gcd_mul_left_dvd_mul_gcd y z z
      rw [Int.gcd_comm z y,gg] at hm
      have hh : Int.gcd (z*z) y=1 := Nat.eq_one_of_dvd_one (by simpa using hm)
      have eq : (d : Int)=(2*y)*y-z*z := by grind
      simpa [eq,Int.gcd_mul_right_sub_left] using hh
    obtain ⟨v,_,_,⟨s,hs⟩⟩ := mod_surject (p := (d : Int)) (by omega) (fun i => y*i) (by
      intro i j hi hi' hj hj' hh
      have h : (d : Int) ∣ y*(i-j) := by simpa [Int.mul_sub] using hh
      have hdv := Int.dvd_gcd_mul_iff_dvd_mul.mpr h
      simp [hdg] at hdv
      by_cases eq : i=j
      · exact eq
      · exact False.elim (not_dvd_small (by omega) (by omega) (by omega) hdv)) 1
    refine ⟨z*v,2*s*(y*v+1)-v^2,?_⟩
    have h1 : (y*v)^2-1=d*s*(y*v+1) := by grind
    have h2 : (d : Int)*v^2=(2*y^2-z^2)*v^2 := by rw [he]
    grind
  · rintro ⟨r,hr⟩
    exact diagonal_of_root_two d r (by omega) hr

#print axioms squarefree_diagonal_iff

/-- Three binary norm models do not exhaust the bounded ternary representations. -/
theorem mixed_square_interval (t : Int) (ht : 0≤t) :
    let k := 294*t+15
    let n := k^2+6
    Represented n ∧ ¬ ∃ a b : Int, n=a^2+b^2 ∨ n=2*b^2-a^2 ∨ n=a^2+2*b^2 := by
  dsimp only
  constructor
  · let k := 294*t+15
    have he : k^2+6=(k-1)^2+(42*t+6)^2-(42*t-1)^2 := by dsimp [k]; grind
    have hk : 15≤k := by dsimp [k]; omega
    have hh1 := square_le (a := k-1) (k := k) (by omega) (by omega)
    have hh2 := square_le (a := 42*t+6) (k := k) (by dsimp [k]; omega) (by dsimp [k]; omega)
    have hh3 := square_le (a := 42*t-1) (k := k) (by dsimp [k]; omega) (by dsimp [k]; omega)
    exact ⟨k-1,42*t+6,42*t-1,he,by change max (max ((k-1)^2) ((42*t+6)^2)) ((42*t-1)^2) ≤ k^2+6; omega⟩
  · rintro ⟨a,b,h⟩
    have h9 : ((294*t+15)^2+6)%9=6 := by
      have he : (294*t+15)^2=9*(98*t+5)^2 := by grind
      omega
    have h49 : ((294*t+15)^2+6)%49=35 := by
      have he : (294*t+15)^2+6=49*(1764*t^2+180*t+4)+35 := by grind
      omega
    have sqred (m x : Int) : x^2%m=((x%m)^2)%m := by
      have e (w : Int) : w^2=w*w := by grind
      rw [e,Int.mul_emod,e]
    have tbl9 : ∀ a b : Fin 9,
        (((a.val : Int)^2+(b.val : Int)^2)%9≠6 ∧
         (2*(b.val : Int)^2-(a.val : Int)^2)%9≠6) := by decide
    have tbl49 : ∀ a b : Fin 49,
        (((a.val : Int)^2+2*(b.val : Int)^2)%49≠35) := by decide
    let repr (m : Nat) (hm : 0<m) (x : Int) : Fin m :=
      ⟨(x%m).toNat, by have := Int.emod_lt_of_pos x (show 0<(m : Int) by omega); omega⟩
    have cast (m : Nat) (hm : 0<m) (x : Int) : ((repr m hm x).val : Int)=x%m := by
      have := Int.emod_nonneg x (show (m : Int)≠0 by omega)
      dsimp [repr]; omega
    have h1 := tbl9 (repr 9 (by decide) a) (repr 9 (by decide) b)
    have h2 := tbl49 (repr 49 (by decide) a) (repr 49 (by decide) b)
    simp only [cast] at h1 h2
    change (((a%9)^2+(b%9)^2)%9≠6 ∧ (2*(b%9)^2-(a%9)^2)%9≠6) at h1
    change ((a%49)^2+2*(b%49)^2)%49≠35 at h2
    have h3 := sqred 9 a
    have h4 := sqred 9 b
    have h5 := sqred 49 a
    have h6 := sqred 49 b
    rcases h with h|h|h
    · clear h49 h2 h5 h6
      omega
    · clear h49 h2 h5 h6
      omega
    · clear h9 h1 h3 h4
      omega

#print axioms mixed_square_interval

theorem binary_lift_bounds (a b c e : Int) (hb : 0≤b) (hc : 0≤c)
    (h : a^2=2*c^2-e^2) :
    a^2+2*b^2=(c+b)^2+(c-b)^2-e^2 ∧
    (max (max ((c+b)^2) ((c-b)^2)) (e^2) ≤ a^2+2*b^2 ↔ e^2≤(c-b)^2) := by
  have order := Int.mul_nonneg hb hc
  have he : a^2+2*b^2=(c+b)^2+(c-b)^2-e^2 := by grind
  have hle : (c-b)^2≤(c+b)^2 := by grind
  exact ⟨he,by omega⟩

theorem lift_divisor (q s h t b : Int) (hs : 0≤s) (ht : 0≤t) (hh : 0≤h)
    (hb : 0≤b) (eq : q^2=2*s^2-h^2)
    (gap : b≤(s-h)*t ∨ (s+h)*t≤b) : Represented ((q*t)^2+2*b^2) := by
  have he : (q*t)^2=2*(s*t)^2-(h*t)^2 := by
    have := congrArg (fun w : Int => w*t^2) eq
    grind
  obtain ⟨hn,bounds⟩ := binary_lift_bounds (q*t) b (s*t) (h*t) hb (Int.mul_nonneg hs ht) he
  refine ⟨s*t+b,s*t-b,h*t,hn,bounds.mpr ?_⟩
  have hp := Int.mul_nonneg hh ht
  rcases gap with gap|gap
  · exact square_le (by grind) (by grind)
  · have hsq := square_le (a := h*t) (k := b-s*t) (by grind) (by grind)
    grind

theorem seven_lift (a b : Int) (ha : 0≤a) (hb : 0≤b) (dvd : 7 ∣ a)
    (gap : 7*b≤4*a ∨ 6*a≤7*b) : Represented (a^2+2*b^2) := by
  obtain ⟨t,rfl⟩ := dvd
  exact lift_divisor 7 5 1 t b (by decide) (by omega) (by decide) hb (by decide) (by omega)

theorem example_2851 : Represented 2851 := by
  exact ⟨50,20,7,by decide,by decide⟩

theorem lift_pell_step (q s : Int) (h : q^2=2*s^2-1) :
    (3*q+4*s)^2=2*(2*q+3*s)^2-1 := by grind

/-- The signs at the ends of two rational intervals locate both real roots. -/
def axisEval (A Y C n : Int) : Int :=
  A*n^2+2*Y*n*100000+C*100000^2

def AxisCrossing (A Y C : Int) : Prop :=
  0<A ∧ 0<axisEval A Y C (-364576) ∧ axisEval A Y C (-364575)<0 ∧
  axisEval A Y C 164575<0 ∧ 0<axisEval A Y C 164576

theorem axis_signs_to_patch {A Y C : Int} (h : AxisCrossing A Y C) :
    (-A≤1000*(Y-A) ∧ 1000*(Y-A)≤A) ∧
    (-A≤1000*(C+6*A) ∧ 1000*(C+6*A)≤A) := by
  obtain ⟨ha,hl,hl',hr,hr'⟩ := h
  dsimp [axisEval] at *
  grind

theorem crossing_represents {A Y C d : Int} (det : Y^2-A*C=d)
    (h : AxisCrossing A Y C) : Represented d := by
  obtain ⟨hy,hc⟩ := axis_signs_to_patch h
  exact unmarked_patch A Y C d 1 A det (by decide) h.1 (by have := h.1; omega)
    (by simpa using hy) (by simpa using hc)

theorem crossing_nonempty : AxisCrossing 1 1 (-6) := by unfold AxisCrossing axisEval; decide

theorem integral_basis_discriminant (A Y C a b c e : Int) (unit : a*e-b*c=1) :
    (A*a*b+Y*(a*e+b*c)+C*c*e)^2 -
    (A*a^2+2*Y*a*c+C*c^2)*(A*b^2+2*Y*b*e+C*e^2) = Y^2-A*C := by
  have id : (A*a*b+Y*(a*e+b*c)+C*c*e)^2 -
    (A*a^2+2*Y*a*c+C*c^2)*(A*b^2+2*Y*b*e+C*e^2) =
    (Y^2-A*C)*(a*e-b*c)^2 := by grind
  rw [id,unit]
  grind

def PacketCrossingStatement : Prop :=
  ∃ D : Nat, ∀ d : Nat, D≤d → SquarefreeNat d → ((d : Int)%4=2 ∨ (d : Int)%4=3) →
    ∃ A Y C : Int, Y^2-A*C=(d : Int) ∧ AxisCrossing A Y C

theorem statement_of_packet_crossing (h : PacketCrossingStatement) : Statement := by
  apply statement_iff_squarefree.mpr
  obtain ⟨D,H⟩ := h
  refine ⟨max 4 D,fun d hd hf => ?_⟩
  by_cases hard : (d : Int)%4=2 ∨ (d : Int)%4=3
  · obtain ⟨A,Y,C,he,hit⟩ := H d (by omega) hf hard
    exact crossing_represents he hit
  · exact partial_result d (by omega) (by omega)

#print axioms binary_lift_bounds
#print axioms lift_divisor
#print axioms seven_lift
#print axioms lift_pell_step
#print axioms example_2851
#print axioms axis_signs_to_patch
#print axioms crossing_nonempty
#print axioms integral_basis_discriminant
#print axioms statement_of_packet_crossing

theorem fundamental_form_primitive (d : Nat) (hd : SquarefreeNat d)
    (hard : (d : Int)%4=2 ∨ (d : Int)%4=3) (A Y C : Int) (he : Y^2-A*C=(d : Int)) :
    ∀ g : Nat, (g : Int) ∣ A → (g : Int) ∣ 2*Y → (g : Int) ∣ C → g ≤ 1 := by
  rintro g ⟨a,ha⟩ ⟨y,hy⟩ ⟨c,hc⟩
  have odd : (g : Int)%2=1 := by
    by_cases h : (g : Int)%2=1
    · exact h
    have even : (g : Int)=2*((g : Int)/2) := by omega
    have prod : A*C=4*(((g : Int)/2)^2*a*c) := by grind
    have := sq_mod_four Y
    omega
  have hhalf : (g : Int)=2*((g : Int)/2)+1 := by omega
  let b := Y-((g : Int)/2)*y
  have hY : Y=g*b := by dsimp [b]; grind
  have fac : (d : Int)=(g : Int)*g*(b^2-a*c) := by grind
  have eq := congrArg Int.natAbs fac
  simp only [Int.natAbs_natCast,Int.natAbs_mul] at eq
  exact hd g (b^2-a*c).natAbs (by grind)

theorem small_packet_avoids_crossing (A Y C : Int) (he : Y^2-A*C=2) :
    ¬AxisCrossing A Y C := by
  intro h
  obtain ⟨_,hc⟩ := axis_signs_to_patch h
  have ha := h.1
  have hprod := Int.mul_nonneg (show 0≤A by omega) (show 0≤ -C-5 by omega)
  have := sq_nonneg' Y
  grind

#print axioms fundamental_form_primitive
#print axioms small_packet_avoids_crossing

/-- The root cylinder l<0 and 3/2<r<5/3, in coefficient signs. -/
def BroadCone (A B C : Int) : Prop :=
  0<A ∧ C<0 ∧ 9*A+12*B+4*C<0 ∧ 0<25*A+30*B+9*C

theorem broad_cone_represents (A B C d : Int) (det : B^2-A*C=d)
    (h : BroadCone A B C) : Represented d := by
  obtain ⟨hA,hC,hl,hr⟩ := h
  by_cases h1 : A%2=1
  · by_cases h2 : C%2=1
    · apply positive_form (-(9*A+12*B+4*C)) (6*A+7*B+2*C) (-(4*A+4*B+C))
        <;> first | omega | grind
    · apply positive_form A (A+B) (A+2*B+C) <;> first | omega | grind
  · apply positive_form (4*A+4*B+C) (-(2*A+3*B+C)) (A+2*B+C)
      <;> first | omega | grind

/-- Coefficients of A X²-2P X Y-Q Y², with roots in (-1,0) and (1,∞). -/
def CFReduced (d A P Q : Int) : Prop :=
  P^2+A*Q=d ∧ 0<A ∧ 0<Q ∧ -2*P<A-Q ∧ A-Q<2*P

theorem reduced_parity_represents {d A P Q : Int} (h : CFReduced d A P Q)
    (odd : A%2=Q%2) : Represented d := by
  obtain ⟨he,hA,hQ,hl,hr⟩ := h
  apply positive_form A P (-Q) <;> first | omega | grind

theorem reduced_parity_iff (d k : Int) (hk : 0≤k) (lo : k^2<d)
    (hi : d<(k+1)^2) (hard : d%4=2 ∨ d%4=3) :
    Represented d ↔ ∃ A P Q : Int, CFReduced d A P Q ∧ A%2=1 ∧ Q%2=1 := by
  constructor
  · intro hh
    obtain ⟨P,u,v,hP,hPk,hu,huv,hp,hs,he⟩ := (factor_criterion d k hk (by omega) hi).mp hh
    have odd : u%2=1 := by
      by_cases h : u%2=1
      · exact h
      have h1 : u=2*(u/2) := by omega
      have h2 : v=2*(v/2) := by omega
      have h3 : u*v=4*((u/2)*(v/2)) := by grind
      have := sq_mod_four P
      omega
    have hsum := square_le (a := u+v) (k := 2*k) (by omega) hs
    have hz : v-u<2*P := by
      by_cases h : v-u<2*P
      · exact h
      have := square_le (a := 2*P) (k := v-u) (by omega) (by omega)
      grind
    exact ⟨u,P,v,⟨he.symm,by omega,by omega,by omega,by omega⟩,odd,by omega⟩
  · rintro ⟨A,P,Q,h,ha,hq⟩
    exact reduced_parity_represents h (by omega)

def cfEval (A P Q x : Int) : Int := A*x^2-2*P*x-Q

/-- One complete quotient of the regular continued fraction. -/
theorem cf_step {d A P Q h : Int} (red : CFReduced d A P Q) (hh : 1≤h)
    (floorLo : cfEval A P Q h < 0) (floorHi : 0 < cfEval A P Q (h+1)) :
    CFReduced d (Q+2*h*P-h^2*A) (h*A-P) A := by
  obtain ⟨he,hA,hQ,hl,hr⟩ := red
  have hprev : cfEval A P Q (h-1)<0 := by
    by_cases h0 : cfEval A P Q (h-1)<0
    · exact h0
    have h1 := Int.mul_nonneg (show 0≤h-1 by omega) (show 0≤ -cfEval A P Q h by omega)
    have h2 := Int.mul_nonneg (Int.mul_nonneg (show 0≤h by omega) (show 0≤h-1 by omega))
        (show 0≤A by omega)
    have h3 := Int.mul_nonneg (show 0≤h by omega) (show 0≤cfEval A P Q (h-1) by omega)
    dsimp [cfEval] at *
    grind
  dsimp [CFReduced,cfEval] at *
  grind

theorem missed_reduced_parity {d A P Q : Int} (red : CFReduced d A P Q)
    (miss : ¬ Represented d) : A%2 ≠ Q%2 := by
  intro h
  exact miss (reduced_parity_represents red h)

theorem odd_digit_restriction {d A P Q h : Int} (r : CFReduced d A P Q)
    (s : CFReduced d (Q+2*h*P-h^2*A) (h*A-P) A)
    (miss : ¬Represented d) (digit : h%2=1) : A%2=0 := by
  have h1 := missed_reduced_parity r miss
  have h2 := missed_reduced_parity s miss
  have hm : (h^2*A)%2=A%2 := by rw [Int.mul_emod,mod_sq,digit]; omega
  have he : 2*h*P=2*(h*P) := by grind
  omega

def TwoOnes (d : Int) : Prop := ∃ A P Q : Int, CFReduced d A P Q ∧
    0<cfEval A P Q 2 ∧ 0<cfEval (Q+2*P-A) (A-P) A 2

theorem two_ones_represents {d : Int} (h : TwoOnes d) : Represented d := by
  obtain ⟨A,P,Q,red,h1,h2⟩ := h
  have one_step {a p q : Int} (r : CFReduced d a p q) (hi : 0<cfEval a p q 2) :
      CFReduced d (q+2*p-a) (a-p) a := by
    have low : cfEval a p q 1<0 := by
      obtain ⟨_,_,_,_,hr⟩ := r
      dsimp [cfEval]; grind
    simpa using cf_step (h := 1) r (by decide) low hi
  have r1 := one_step red h1
  have r2 := one_step r1 h2
  apply Classical.byContradiction
  intro miss
  have parity {a p q : Int} (r : CFReduced d a p q) (s : CFReduced d (q+2*p-a) (a-p) a) :
      a%2=0 := odd_digit_restriction (h := 1) r (by simpa using s) miss (by decide)
  have := parity red r1
  have := parity r1 r2
  have := missed_reduced_parity r1 miss
  omega

/-- Translating the predecessor by h-1 places its two roots in the broad cone. -/
theorem preceding_two_ones_cone {d A P Q h : Int} (r : CFReduced d A P Q)
    (s : CFReduced d (Q+2*h*P-h^2*A) (h*A-P) A)
    (one : 0<cfEval (Q+2*h*P-h^2*A) (h*A-P) A 2)
    (two : 0<cfEval (A+2*(h*A-P)-(Q+2*h*P-h^2*A))
       ((Q+2*h*P-h^2*A)-(h*A-P)) (Q+2*h*P-h^2*A) 2) :
    BroadCone A (A*(h-1)-P) (cfEval A P Q (h-1)) := by
  dsimp [CFReduced,cfEval,BroadCone] at *
  grind

/-- Only the remaining squarefree discriminants need a point in the cylinder. -/
def WordHitStatement : Prop := ∃ D : Nat, ∀ d : Nat, D≤d → SquarefreeNat d →
  ∀ k : Int, 0≤k → k^2<(d : Int) → (d : Int)<(k+1)^2 → ((d : Int)-k^2)%4=2 → TwoOnes d

def OddReducedStatement : Prop := ∃ D : Nat, ∀ d : Nat, D≤d → SquarefreeNat d →
  ∀ k : Int, 0≤k → k^2<(d : Int) → (d : Int)<(k+1)^2 → ((d : Int)-k^2)%4=2 →
    ∃ A P Q : Int, CFReduced d A P Q ∧ A%2=1 ∧ Q%2=1

theorem statement_iff_odd_reduced : Statement ↔ OddReducedStatement := by
  constructor
  · intro h
    obtain ⟨D,H⟩ := statement_iff_squarefree.mp h
    refine ⟨D,fun d hd hf k hk lo hi rem => ?_⟩
    have := sq_mod_four k
    exact (reduced_parity_iff d k hk lo hi (by omega)).mp (H d hd hf)
  · rintro ⟨D,H⟩
    apply statement_iff_window.mpr
    refine ⟨D,fun d hd hf k hk lo hi rem => ?_⟩
    have := sq_mod_four k
    apply (geometric_window_iff d k hk lo hi (by omega)).mp
    exact (reduced_parity_iff d k hk lo hi (by omega)).mpr (H d hd hf k hk lo hi rem)

theorem statement_of_word_hit (h : WordHitStatement) : Statement := by
  obtain ⟨D,H⟩ := h
  apply statement_iff_odd_reduced.mpr
  refine ⟨D,fun d hd hf k hk lo hi rem => ?_⟩
  have := sq_mod_four k
  exact (reduced_parity_iff d k hk lo hi (by omega)).mp (two_ones_represents (H d hd hf k hk lo hi rem))

#print axioms statement_iff_odd_reduced
#print axioms broad_cone_represents
#print axioms reduced_parity_iff
#print axioms cf_step
#print axioms odd_digit_restriction
#print axioms preceding_two_ones_cone
#print axioms statement_of_word_hit

/-- An exact divisor test for the single regular continued-fraction word 11.
The three endpoint comparisons use only integer squares. -/
def InWordBand (d P A : Int) : Prop :=
  0<P ∧ P^2<d ∧ 0<A ∧ A ∣ d-P^2 ∧ d<(A+P)^2 ∧
    0<2*A-P ∧ d<(2*A-P)^2 ∧ (3*A-2*P)^2<4*d

instance (d P A : Int) : Decidable (InWordBand d P A) := by unfold InWordBand; infer_instance

theorem two_ones_iff_divisor_band (d : Int) : TwoOnes d ↔ ∃ P A : Int, InWordBand d P A := by
  constructor
  · rintro ⟨A,P,Q,⟨he,ha,hq,hl,hr⟩,h1,h2⟩
    dsimp [cfEval] at h1 h2
    have u := Int.mul_pos ha hq
    have v := Int.mul_pos ha (show 0<A+2*P-Q by omega)
    have w := Int.mul_pos ha (show 0<4*A-4*P-Q by grind)
    have t := Int.mul_pos ha (show 0<4*Q+12*P-9*A by grind)
    exact ⟨P,A,by unfold InWordBand; refine ⟨by omega,by omega,ha,⟨Q,by omega⟩,?_,?_,?_,?_⟩ <;> grind⟩
  · rintro ⟨P,A,h⟩
    obtain ⟨hp,hd,ha,⟨Q,e⟩,hl,_,hu,hr⟩ := h
    have pos (t : Int) (ht : 0<A*t) : 0<t :=
      Int.pos_of_mul_pos_right ht (by omega)
    have hq : 0<Q := pos Q (by omega)
    have hleft : 0<A+2*P-Q := pos _ (by grind)
    have h1 : 0<4*A-4*P-Q := pos _ (by grind)
    have h2 : 0<4*Q+12*P-9*A := pos _ (by grind)
    exact ⟨A,P,Q,⟨by omega,ha,hq,by omega,by omega⟩,by dsimp [cfEval]; grind,by dsimp [cfEval]; grind⟩

/-- Index the reduced states by (aᵢ₊₁,pᵢ,aᵢ). -/
theorem chain_parity_hit {d : Int} (a p digit : Nat → Int)
    (red : ∀ i, CFReduced d (a (i+1)) (p i) (a i))
    (nextA : ∀ i, a (i+2)=a i+2*digit i*p i-(digit i)^2*a (i+1))
    (nextP : ∀ i, p (i+1)=digit i*a (i+1)-p i)
    (hit : (∃ j : Nat, j%2=1 ∧ a j=a 0) ∨
      (∃ i j : Nat, i%2≠j%2 ∧ digit i%2=1 ∧ digit j%2=1)) : Represented d := by
  apply Classical.byContradiction
  intro miss
  have alternates (i : Nat) : (a i+(i : Int))%2=(a 0)%2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have diff := missed_reduced_parity (red i) miss
      omega
  have oddDigit (i : Nat) (odd : digit i%2=1) : a (i+1)%2=0 := by
    apply odd_digit_restriction (red i) _ miss odd
    rw [←nextA i,←nextP i]
    exact red (i+1)
  rcases hit with ⟨j,hj,he⟩ | ⟨i,j,hn,hi,hj⟩
  · have := alternates j
    omega
  · have := alternates (i+1)
    have := alternates (j+1)
    have := oddDigit i hi
    have := oddDigit j hj
    omega

theorem example_6683 : Represented 6683 := ⟨44,74,27,by decide⟩

private theorem band_bounded {d P A k : Int} (hk : 0≤k) (hi : d<(k+1)^2)
    (h : InWordBand d P A) : 0≤P ∧ P≤k ∧ 0≤A ∧ A≤2*k+1 := by
  obtain ⟨hp,hd,ha,_,_,_,_,hb⟩ := h
  have pk : P≤k := by
    by_cases le : P≤k
    · exact le
    have := square_le (a := k+1) (k := P) (by omega) (by omega)
    omega
  by_cases ha' : A≤2*k+1
  · omega
  have hs := square_le (a := 2*(k+1)) (k := 3*A-2*P) (by omega) (by omega)
  grind

private theorem word_finite_exclusion {d : Int} {k : Nat} (hi : d<((k : Int)+1)^2)
    (test : ∀ p : Fin (k+1), ∀ a : Fin (2*k+2), ¬InWordBand d (p.val : Int) (a.val : Int)) :
    ¬TwoOnes d := by
  intro hit
  obtain ⟨p,a,b⟩ := (two_ones_iff_divisor_band d).mp hit
  obtain ⟨hp,pk,ha,ak⟩ := band_bounded (by omega : 0≤(k : Int)) hi b
  let pf : Fin (k+1) := ⟨p.toNat,by omega⟩
  let af : Fin (2*k+2) := ⟨a.toNat,by omega⟩
  apply test pf af
  simpa [pf,af,Int.toNat_of_nonneg hp,Int.toNat_of_nonneg ha] using b

theorem example_70_without_word : Represented 70 ∧ ¬ TwoOnes 70 := by
  refine ⟨⟨5,7,2,by decide⟩,word_finite_exclusion (k := 8) (by decide) ?_⟩
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
theorem example_6683_without_word : ¬ TwoOnes 6683 := by
  apply word_finite_exclusion (k := 81) (by decide)
  decide

#print axioms two_ones_represents
#print axioms two_ones_iff_divisor_band
#print axioms chain_parity_hit
#print axioms example_70_without_word
#print axioms example_6683
#print axioms example_6683_without_word

/-- A lifted root sufficiently far from either end of [0,A] gives the word 11. -/
private theorem interior_root_word {d A t u : Int} (ht : 0<t) (hu : t≤2*u ∧ 2*u≤A)
    (lo : A^2<d) (hi : 4*d<(2*A+t)^2) (root : A ∣ d-u^2) : TwoOnes d := by
  have h1 := square_le (a := 2*A+t) (k := 2*(A+u)) (by omega) (by omega)
  have h2 := square_le (a := A+u) (k := A+(A-u)) (by omega) (by omega)
  have h3 := square_le (a := A+2*u) (k := 2*A) (by omega) (by omega)
  have h4 := square_le (a := A-u) (k := A) (by omega) (by omega)
  obtain ⟨w,hw⟩ := root
  apply (two_ones_iff_divisor_band d).mpr
  exact ⟨A-u,A,by unfold InWordBand; refine ⟨by omega,by omega,by omega,⟨w-A+2*u,by grind⟩,?_,?_,?_,?_⟩ <;> grind⟩

private theorem center_root (A x : Int) (hA : 0<A) :
    ∃ r : Int, -A≤2*r ∧ 2*r≤A ∧ A ∣ x-r := by
  have e := Int.emod_add_mul_ediv x A
  have l := Int.emod_nonneg x (show A≠0 by omega)
  have b := Int.emod_lt_of_pos x hA
  by_cases c : 2*(x%A)≤A
  · exact ⟨x%A,by omega,c,x/A,by grind⟩
  · exact ⟨x%A-A,by omega,by omega,x/A+1,by grind⟩

/-- Two distinct roots modulo A on the same residue modulo t cannot both
be at signed distance strictly less than t/2 from a multiple of A. -/
theorem spaced_roots_word {d A t x y : Int} (ht : 0<t) (hA : 0<A)
    (factor : t ∣ A) (lo : A^2<d) (hi : 4*d<(2*A+t)^2)
    (rx : A ∣ d-x^2) (ry : A ∣ d-y^2)
    (same : t ∣ x-y) (distinct : ¬ A ∣ x-y) : TwoOnes d := by
  obtain ⟨r,rl,ru,ar⟩ := center_root A x hA
  obtain ⟨s,sl,su,as'⟩ := center_root A y hA
  have shift {v w : Int} (hr : A ∣ d-v^2) (hc : A ∣ v-w) : A ∣ d-w^2 := by
    obtain ⟨j,hj⟩ := hr
    obtain ⟨k,hk⟩ := hc
    exact ⟨j+k*(v+w),by grind⟩
  have useRoot {v : Int} (l : -A≤2*v) (u : 2*v≤A) (b : A ∣ d-v^2)
      (far : t≤2*v ∨ t≤ -2*v) : TwoOnes d := by
    rcases far with h | h
    · exact interior_root_word ht ⟨h,u⟩ lo hi b
    · apply interior_root_word (u := -v) ht ⟨by omega,by omega⟩ lo hi
      rwa [show (-v)^2=v^2 by grind]
  have congr {m : Int} (hx : m ∣ x-r) (hy : m ∣ y-s) (h : m ∣ x-y) : m ∣ r-s := by
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    obtain ⟨k,hk⟩ := h
    exact ⟨k-i+j,by grind⟩
  by_cases hr : t≤2*r ∨ t≤ -2*r
  · exact useRoot rl ru (shift rx ar) hr
  by_cases hs : t≤2*s ∨ t≤ -2*s
  · exact useRoot sl su (shift ry as') hs
  have ne : r-s≠0 := by
    intro he
    obtain ⟨i,hi⟩ := ar
    obtain ⟨j,hj⟩ := as'
    exact distinct ⟨i-j,by grind⟩
  exact False.elim (not_dvd_small ht (by omega) ne
    (congr (Int.dvd_trans factor ar) (Int.dvd_trans factor as') same))

private theorem crt_prime_root {d q t b s : Int} (hq : Prime q) (unit : ¬q ∣ t)
    (rt : t ∣ d-b^2) (rs : q ∣ d-s^2) : ∃ x : Int, q*t ∣ d-x^2 ∧ t ∣ x-b ∧ q ∣ x-s := by
  obtain ⟨w,⟨m,hm⟩⟩ := prime_inverse hq unit
  let x := b+t*(w*(s-b))
  have ex : x-s=q*(m*(s-b)) := by dsimp [x]; grind
  have xt : t ∣ d-x^2 := by
    obtain ⟨v,hv⟩ := rt
    exact ⟨v-w*(s-b)*(x+b),by dsimp [x]; grind⟩
  have xq : q ∣ d-x^2 := by
    obtain ⟨v,hv⟩ := rs
    exact ⟨v-m*(s-b)*(x+s),by grind⟩
  obtain ⟨v,hv⟩ := xt
  rw [hv] at xq
  obtain ⟨j,hj⟩ := prime_cancel' hq unit xq
  exact ⟨x,⟨j,by grind⟩,⟨w*(s-b),by dsimp [x]; grind⟩,⟨m*(s-b),ex⟩⟩

/-- The two CRT branches at q suffice whenever A=q*t is close enough to √d. -/
theorem split_factor_word {d q t b c : Int} (hq : Prime q) (ht : 0<t)
    (unit : ¬ q ∣ t) (branches : ¬ q ∣ 2*c)
    (rt : t ∣ d-b^2) (rq : q ∣ d-c^2)
    (lo : (q*t)^2<d) (hi : 4*d<(2*(q*t)+t)^2) : TwoOnes d := by
  obtain ⟨x,rx,⟨i,hi'⟩,⟨u,hu⟩⟩ := crt_prime_root hq unit rt rq
  obtain ⟨y,ry,⟨j,hj⟩,⟨v,hv⟩⟩ := crt_prime_root (s := -c) hq unit rt (by rwa [show (-c)^2=c^2 by grind])
  apply spaced_roots_word ht (Int.mul_pos (by have := hq.1; omega) ht)
      ⟨q,by grind⟩ lo hi rx ry ⟨i-j,by grind⟩
  rintro ⟨z,hz⟩
  exact branches ⟨t*z-u+v,by grind⟩

#print axioms spaced_roots_word
#print axioms split_factor_word

private theorem adjacent_cut (T : Nat → Prop) {J : Nat} (start : T 0) (finish : ¬T J) :
    ∃ i, i<J ∧ T i ∧ ¬T (i+1) := by
  induction J with
  | zero => exact False.elim (finish start)
  | succ J ih =>
    by_cases h : T J
    · exact ⟨J,by omega,h,finish⟩
    · obtain ⟨i,hi,ti,ni⟩ := ih h
      exact ⟨i,by omega,ti,ni⟩

private theorem int_power_grows {p : Int} (hp : 1<p) (i : Nat) : (i : Int)+1≤p^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Int.pow_succ]
    have := Int.mul_le_mul_of_nonneg_left (show 2≤p by omega) (show 0≤p^i by omega)
    omega

private theorem power_bracket {r x : Int} (hr : 1<r) (hx : 0<x) :
    ∃ j : Nat, r^j≤x ∧ x<r^(j+1) := by
  have big := int_power_grows hr (x.toNat+1)
  obtain ⟨j,_,l,u⟩ := adjacent_cut (fun i => r^i≤x) (J := x.toNat+1) (by simp; omega) (by omega)
  exact ⟨j,l,by omega⟩

private theorem prime_not_dvd_power {p r : Int} (hp : Prime p) (unit : ¬p ∣ r) (m : Nat) :
    ¬p ∣ r^m := by
  induction m with
  | zero => simp only [Int.pow_zero]; exact not_dvd_small (by have := hp.1; omega) (by have := hp.1; omega) (by decide)
  | succ m ih =>
    rw [Int.pow_succ']
    exact fun h => ih (prime_cancel' hp unit h)

private theorem independent_exponents {p r : Int} (hp : Prime p) (unit : ¬p ∣ r)
    {i j m n : Nat} (e : p^i*r^m=p^j*r^n) : i=j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      simp only [Int.pow_zero,Int.one_mul,Int.pow_succ] at e
      exact False.elim (prime_not_dvd_power hp unit m ⟨p^j*r^n,by grind⟩)
  | succ i ih =>
    cases j with
    | zero =>
      simp only [Int.pow_zero,Int.one_mul,Int.pow_succ] at e
      exact False.elim (prime_not_dvd_power hp unit n ⟨p^i*r^m,by grind⟩)
    | succ j =>
      apply congrArg Nat.succ
      apply ih
      apply Int.eq_of_mul_eq_mul_left (a := p) (by have := hp.1; omega)
      simp only [Int.pow_succ] at e
      grind

private def SmoothPair (p r x : Int) : Prop := ∃ i j : Nat, x=p^i*r^j

private theorem smooth_mul {p r x y : Int} (hx : SmoothPair p r x) (hy : SmoothPair p r y) :
    SmoothPair p r (x*y) := by
  obtain ⟨i,j,rfl⟩ := hx
  obtain ⟨k,l,rfl⟩ := hy
  exact ⟨i+k,j+l,by simp only [Int.pow_add]; grind⟩

private theorem smooth_pow {p r x : Int} (hx : SmoothPair p r x) (n : Nat) : SmoothPair p r (x^n) := by
  induction n with
  | zero => exact ⟨0,0,by simp⟩
  | succ n ih => rw [Int.pow_succ]; exact smooth_mul ih hx

private theorem close_smooth_pair {p r K : Int} (hp : Prime p) (hr : 1<r) (unit : ¬p ∣ r)
    (hK : 1≤K) : ∃ V U : Int, SmoothPair p r V ∧ SmoothPair p r U ∧
          0<V ∧ V<U ∧ K*U<(K+1)*V := by
  have pos (i : Nat) : 0<p^i := Int.pow_pos (by have := hp.1; omega)
  have rb (i : Nat) := power_bracket hr (pos i)
  let e (i : Nat) : Nat := Classical.choose (rb i)
  have br (i : Nat) : r^(e i)≤p^i ∧ p^i<r^(e i+1) := Classical.choose_spec (rb i)
  let b (i : Nat) := K*p^i/r^(e i)
  have rpos (i : Nat) : 0<r^(e i) := Int.pow_pos (by omega)
  have bpos (i : Nat) : 0≤b i := Int.ediv_nonneg (Int.mul_nonneg (by omega) (by have := pos i; omega)) (by have := rpos i; omega)
  have bound (i : Nat) : b i<K*r := by
    apply (Int.ediv_lt_iff_lt_mul (rpos i)).mpr
    have h := (br i).2
    rw [Int.pow_succ] at h
    have := Int.mul_lt_mul_of_pos_left h (show 0<K by omega)
    grind
  obtain ⟨i,j,_,_,ne,eq⟩ := collision ((K*r).toNat+1) (K*r).toNat (by omega)
    (fun i => (b i).toNat) (fun i _ => by have := bpos i; have := bound i; omega)
  have bin : b i=b j := by have := bpos i; have := bpos j; omega
  have small (i j : Nat) (hb : b i=b j) : K*(p^i*r^(e j)) < (K+1)*(p^j*r^(e i)) := by
    have h1 := Int.lt_mul_ediv_self_add (x := K*p^i) (rpos i)
    change K*p^i<r^(e i)*b i+r^(e i) at h1
    rw [hb] at h1
    have h2 := Int.mul_ediv_self_le (x := K*p^j) (by have := rpos j; omega : r^(e j)≠0)
    change r^(e j)*b j≤K*p^j at h2
    have a := Int.mul_lt_mul_of_pos_right h1 (rpos j)
    have c := Int.mul_le_mul_of_nonneg_right h2 (show 0≤r^(e i) by have := rpos i; omega)
    have f := Int.mul_le_mul_of_nonneg_right (br j).1 (show 0≤r^(e i) by have := rpos i; omega)
    grind
  have neq : p^i*r^(e j)≠p^j*r^(e i) := fun h => ne (independent_exponents hp unit h)
  by_cases l : p^i*r^(e j)<p^j*r^(e i)
  · exact ⟨_,_,⟨i,e j,rfl⟩,⟨j,e i,rfl⟩,Int.mul_pos (pos i) (rpos j),l,small j i bin.symm⟩
  · exact ⟨_,_,⟨j,e i,rfl⟩,⟨i,e j,rfl⟩,Int.mul_pos (pos j) (rpos i),by omega,small i j bin⟩

private theorem grid_span {V U p : Int} (v : 0<V) (u : V<U) (hp : 1<p) :
    ∃ J : Nat, p*V^J≤U^J := by
  have bern (i : Nat) : (V+(i : Int))*V^i≤V*U^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have a := Int.mul_le_mul_of_nonneg_right ih (show 0≤U by omega)
      have b := Int.mul_le_mul_of_nonneg_left (show V+1≤U by omega)
        (show 0≤(V+(i : Int))*V^i from Int.mul_nonneg (by omega) (by have := Int.pow_pos (m := i) v; omega))
      have c := Int.mul_nonneg (show 0≤(i : Int) by omega) (show 0≤V^i by have := Int.pow_pos (m := i) v; omega)
      simp only [Int.pow_succ,Int.natCast_succ]
      grind
  let J := (p*V).toNat
  have e : (J : Int)=p*V := Int.toNat_of_nonneg (Int.mul_nonneg (by omega) (by omega))
  have b := bern J
  rw [e] at b
  have c := Int.mul_nonneg (show 0≤V by omega) (show 0≤V^J by have := Int.pow_pos (m := J) v; omega)
  exact ⟨J,(Int.mul_le_mul_left v).mp (by grind)⟩

private theorem smooth_mesh {p r K B : Int} (hp : Prime p) (hr : 1<r)
    (unit : ¬p ∣ r) (hK : 1≤K) (hB : 0<B) :
    ∃ H : Int, 0<H ∧ ∀ k : Int, H≤k → ∃ t w : Int, SmoothPair p r t ∧
      0<t ∧ B*t≤k ∧ k<B*w ∧ K*w≤(K+1)*t := by
  obtain ⟨V,U,sv,su,v,u,ratio⟩ := close_smooth_pair hp hr unit hK
  obtain ⟨J,span⟩ := grid_span v u hp.1
  have scale := Int.mul_pos hB (Int.pow_pos (m := J) v)
  refine ⟨B*V^J,scale,fun k hk => ?_⟩
  obtain ⟨s,ls,rs⟩ := power_bracket hp.1 (show 0<k/(B*V^J) by
    apply (Int.le_ediv_iff_mul_le scale).mpr
    simpa using hk)
  have l := (Int.le_ediv_iff_mul_le scale).mp ls
  have rr := (Int.ediv_lt_iff_lt_mul scale).mp rs
  rw [Int.pow_succ] at rr
  have ps := Int.pow_pos (m := s) (show 0<p by have := hp.1; omega)
  have up := Int.mul_le_mul_of_nonneg_left span (show 0≤B*p^s by have := Int.mul_pos hB ps; omega)
  let g (j : Nat) := p^s*V^(J-j)*U^j
  obtain ⟨j,hj,left,right⟩ := adjacent_cut (fun j => B*g j≤k) (J := J)
      (by dsimp [g]; simp; grind) (by dsimp [g]; simp; grind)
  let c := p^s*V^(J-(j+1))*U^j
  have cp := Int.mul_pos (Int.mul_pos ps (Int.pow_pos (m := J-(j+1)) v)) (Int.pow_pos (m := j) (show 0<U by omega))
  have g0 : g j=c*V := by
    dsimp [g,c]
    rw [show J-j=(J-(j+1))+1 by omega,Int.pow_succ]
    grind
  have g1 : g (j+1)=c*U := by dsimp [g,c]; rw [Int.pow_succ U]; grind
  have close := Int.mul_lt_mul_of_pos_left ratio cp
  have sp : SmoothPair p r p := ⟨1,0,by simp [Int.pow_one]⟩
  exact ⟨g j,g (j+1),smooth_mul (smooth_mul (smooth_pow sp s) (smooth_pow sv (J-j))) (smooth_pow su j),
    by rw [g0]; exact Int.mul_pos cp v,left,by omega,by rw [g0,g1]; grind⟩


/-- The unique reduced state with Q=1 yields a word on this part of each square interval. -/
theorem fractional_interval_word (k t : Int) (hk : 1≤k)
    (lo : 4*k+1<4*t) (hi : 9*t<12*k+4) : TwoOnes (k^2+t) := by
  refine ⟨t,k,1,⟨by grind,by omega,by decide,by omega,by omega⟩,?_,?_⟩ <;> dsimp [cfEval] <;> grind

#print axioms fractional_interval_word

private theorem distinct_prime_unit {p r : Int} (hp : Prime p) (hr : Prime r) (ne : p≠r) : ¬p ∣ r := by
  rintro ⟨v,hv⟩
  have pp := hp.1
  have rp := hr.1
  have vp : 0<v := Int.pos_of_mul_pos_right (by omega : 0<p*v) (by omega)
  by_cases one : v=1
  · grind
  · exact hr.2 ⟨p,v,pp,by omega,hv⟩

private theorem root_derivative_unit {p d b : Int} (hp : Prime p) (odd : 2<p)
    (unit : ¬p ∣ d) (root : p ∣ d-b^2) : ¬p ∣ 2*b := by
  intro hd
  obtain ⟨z,hz⟩ := prime_cancel' hp (not_dvd_small (by omega) (by omega) (by decide : (2 : Int)≠0)) hd
  obtain ⟨y,hy⟩ := root
  exact unit ⟨y+z*b,by grind⟩

private theorem lift_root_at_factor {d p t b : Int} (hp : Prime p) (odd : 2<p)
    (unit : ¬p ∣ d) (factor : p ∣ t) (root : t ∣ d-b^2) : ∃ x : Int, t*p ∣ d-x^2 := by
  obtain ⟨w,⟨v,hv⟩⟩ := prime_inverse hp (root_derivative_unit hp odd unit (Int.dvd_trans factor root))
  obtain ⟨m,hm⟩ := factor
  obtain ⟨s,hs⟩ := root
  exact ⟨b+t*(w*s),-v*s-m*(w*s)^2,by grind⟩

/-- d is a nonzero quadratic residue modulo p, when p is prime. -/
def UnitSquareAt (p d : Int) : Prop := ¬p ∣ d ∧ ∃ b : Int, p ∣ d-b^2

private theorem roots_on_smooth_pair {p r t d : Int} (hp : Prime p) (hr : Prime r) (ne : p≠r)
    (po : 2<p) (ro : 2<r) (sp : UnitSquareAt p d) (sr : UnitSquareAt r d)
    (smooth : SmoothPair p r t) : ∃ x : Int, (p*r*t) ∣ d-x^2 := by
  obtain ⟨pu,b,pb⟩ := sp
  obtain ⟨ru,c,rc⟩ := sr
  obtain ⟨x,seed,_,_⟩ := crt_prime_root hp (distinct_prime_unit hp hr ne) rc pb
  obtain ⟨i,j,rfl⟩ := smooth
  have first (n : Nat) : ∃ x : Int, p*r*p^n ∣ d-x^2 := by
    induction n with
    | zero => exact ⟨x,by simpa using seed⟩
    | succ n ih =>
      obtain ⟨b,hb⟩ := ih
      obtain ⟨b',hb'⟩ := lift_root_at_factor hp po pu (show p ∣ p*r*p^n from ⟨r*p^n,by grind⟩) hb
      exact ⟨b',by rwa [Int.pow_succ,show p*r*(p^n*p)=p*r*p^n*p by grind]⟩
  induction j with
  | zero => simpa using first i
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨b',hb'⟩ := lift_root_at_factor hr ro ru (show r ∣ p*r*(p^i*r^j) from ⟨p*(p^i*r^j),by grind⟩) hb
    exact ⟨b',by rwa [Int.pow_succ r,show p*r*(p^i*(r^j*r))=p*r*(p^i*r^j)*r by grind]⟩

/-- The threshold is chosen before d. No squarefreeness assumption is needed. -/
theorem three_split_primes_word {p r q : Int} (hp : Prime p) (hr : Prime r) (hq : Prime q)
    (po : 2<p) (ro : 2<r) (qo : 2<q) (pr : p≠r) (qp : q≠p) (qr : q≠r) :
    ∃ D : Int, ∀ d : Int, D≤d → (¬∃ z : Int, z^2=d) →
      UnitSquareAt p d → UnitSquareAt r d → UnitSquareAt q d → TwoOnes d := by
  have pos := Int.mul_pos (show 0<p by omega) (show 0<r by omega)
  have bp := Int.mul_pos (show 0<q by omega) pos
  obtain ⟨H,hH,mesh⟩ := smooth_mesh (K := 2*q) hp hr.1 (distinct_prime_unit hp hr pr) (by omega) bp
  refine ⟨H^2+1,fun d large ns sp sr sq => ?_⟩
  obtain ⟨k,hk,kl,ku⟩ := isqrt_bounds d (by have := sq_nonneg' H; omega)
  have hkH : H≤k := by
    by_cases h : H≤k
    · exact h
    have := square_le (a := k+1) (k := H) (by omega) (by omega)
    omega
  obtain ⟨t,w,st,ht,le,lt,ratio⟩ := mesh k hkH
  obtain ⟨x,root⟩ := roots_on_smooth_pair hp hr pr po ro sp sr st
  have qt : ¬q ∣ p*r*t := by
    obtain ⟨i,j,e⟩ := st
    intro h
    rw [e,Int.mul_assoc] at h
    have u := distinct_prime_unit hq hp qp
    have v := distinct_prime_unit hq hr qr
    exact prime_not_dvd_power hq v j (prime_cancel' hq (prime_not_dvd_power hq u i)
      (prime_cancel' hq v (prime_cancel' hq u h)))
  obtain ⟨qu,c,rootq⟩ := sq
  apply split_factor_word hq (Int.mul_pos pos ht) qt (root_derivative_unit hq qo qu rootq) root rootq
  · have posA := Int.mul_pos bp ht
    have al := square_le (a := (q*(p*r))*t) (k := k) (by omega) le
    have neq : k^2≠d := fun eq => ns ⟨k,eq⟩
    grind
  · have m := Int.mul_le_mul_of_nonneg_left ratio (show 0≤p*r by omega)
    have upper : 2*(k+1)≤2*(q*(p*r*t))+p*r*t := by grind
    have h := square_le (a := 2*(k+1)) (by omega) upper
    grind

#print axioms three_split_primes_word

/-- The trace of the product of two traceless matrices attached to forms. -/
def pairTrace (A P Q a p q : Int) := 2*P*p+A*q+a*Q

theorem close_pair_trace {d A P Q a p q H : Int}
    (f : P^2+A*Q=d) (g : p^2+a*q=d) (ba : -H≤A-a ∧ A-a≤H)
    (bp : -H≤P-p ∧ P-p≤H) (bq : -H≤Q-q ∧ Q-q≤H) :
    -H^2≤2*d-pairTrace A P Q a p q ∧ 2*d-pairTrace A P Q a p q≤2*H^2 := by
  have := box_mul ba bq
  have := square_le bp.1 bp.2
  have := sq_nonneg' (P-p)
  unfold pairTrace
  grind

private theorem square_ratio_integral {u v d : Int} (hv : v≠0) (h : u^2=d*v^2) :
    ∃ z : Int, z^2=d := by
  have dvd : v^2 ∣ u^2 := ⟨d,by grind⟩
  obtain ⟨z,hz⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp dvd
  refine ⟨z,Int.eq_of_mul_eq_mul_left (a := v^2) (by have := sq_pos' hv; omega) ?_⟩
  grind

theorem pair_trace_diagonal {d A P Q a p q : Int}
    (f : P^2+A*Q=d) (g : p^2+a*q=d) (hA : 0<A)
    (ns : ¬∃ z : Int, z^2=d) (h : pairTrace A P Q a p q=2*d) :
    A=a ∧ P=p ∧ Q=q := by
  unfold pairTrace at h
  have eq : (A*p-a*P)^2=d*(A-a)^2 := by grind
  have ea : A=a := by
    by_cases e : A=a
    · exact e
    · exact False.elim (ns (square_ratio_integral (by omega) eq))
  subst a
  have ep : P=p := by
    by_cases e : P=p
    · exact e
    · have nz : A*(p-P)≠0 := Int.mul_ne_zero (by omega) (by omega)
      have z := sq_pos' nz
      grind
  subst p
  exact ⟨rfl,rfl,Int.eq_of_mul_eq_mul_left (by omega : A≠0) (by omega)⟩

/-- Determinant of the commutator; no division by 2. -/
theorem pair_commutator_det {d A P Q a p q : Int} (f : P^2+A*Q=d) (g : p^2+a*q=d) :
    -(Q*a-q*A)^2-4*(P*q-p*Q)*(A*p-a*P)=4*d^2-(pairTrace A P Q a p q)^2 := by
  unfold pairTrace
  grind

/-- In a basis lifting the common cyclic line modulo t, both lower-left
entries are multiples of t. The index is then a divisor of the determinant. -/
theorem stable_index_divides {d A P Q a p q t : Int} (f : P^2+A*Q=d) (g : p^2+a*q=d)
    (h : t ∣ A) (h' : t ∣ a) : t ∣ 4*d^2-(pairTrace A P Q a p q)^2 := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  rw [←pair_commutator_det f g]
  exact ⟨-(Q*v-q*u)*(Q*a-q*A)-4*(P*q-p*Q)*(u*p-v*P),by grind⟩

private def isReduced (d : Nat) (a p : Nat) : Bool :=
  let A : Int := a
  let P : Int := p
  let Q := ((d : Int)-P^2)/A
  decide (P^2+A*Q=d ∧ 0<A ∧ 0<Q ∧ -2*P<A-Q ∧ A-Q<2*P)

/-- Enumerate (A,P); the determinant then determines Q uniquely. -/
def reducedPairs (d : Nat) : List (Nat × Nat) :=
  (List.range (2*d.sqrt+2)).flatMap fun a =>
    (((List.range (d.sqrt+1)).filter (isReduced d a)).map fun p => (a,p))

theorem mem_reducedPairs {d a p : Nat} :
    (a,p) ∈ reducedPairs d ↔ ∃ q : Int, CFReduced d a p q := by
  constructor
  · intro h
    obtain ⟨a',_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨p',hp,eq⟩ := List.mem_map.mp h
    cases eq
    have := (List.mem_filter.mp hp).2
    refine ⟨((d : Int)-(p : Int)^2)/(a : Int),?_⟩
    simpa only [isReduced,decide_eq_true_eq,CFReduced] using this
  · rintro ⟨q,h⟩
    obtain ⟨eq,ha,hq,l,r⟩ := h
    have pos := Int.mul_pos ha hq
    let k : Int := d.sqrt
    have hi : (d : Int)<(k+1)^2 := by
      change (d : Int)<(↑(d.sqrt.succ) : Int)^2
      simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,←Int.natCast_mul]
      have := Nat.lt_succ_sqrt d
      omega
    have pk : (p : Int)≤k := by
      by_cases h : (p : Int)≤k
      · exact h
      · have := square_le (a := k+1) (k := (p : Int)) (by dsimp [k]; omega) (by omega)
        omega
    have ak : (a : Int)≤2*k+1 := by
      by_cases h : (a : Int)≤2*k+1
      · exact h
      · have lt := Int.mul_pos (show 0<2*(p : Int)-((a : Int)-q) by omega)
            (show 0<2*(p : Int)+((a : Int)-q) by omega)
        have hsq := square_le (a := 2*(k+1)) (k := (a : Int)+q) (by dsimp [k]; omega) (by omega)
        grind
    dsimp [k] at pk ak
    have rem : (d : Int)-(p : Int)^2=q*(a : Int) := by grind
    have div : ((d : Int)-(p : Int)^2)/(a : Int)=q := by rw [rem,Int.mul_ediv_cancel _ (by omega)]
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨p,?_,rfl⟩⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega),?_⟩
    simp [isReduced,div,eq,hq,l,r]
    omega

theorem reducedPairs_nodup (d : Nat) : (reducedPairs d).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    exact (List.Pairwise.filter _ (List.nodup_range (n := d.sqrt+1))).imp
      (fun h e => h (congrArg Prod.snd e))
  · apply (List.nodup_range (n := 2*d.sqrt+2)).imp
    intro a b ne x hx y hy eq
    obtain ⟨u,_,eu⟩ := List.mem_map.mp hx
    obtain ⟨v,_,ev⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst (eu.trans (eq.trans ev.symm)))

def reducedCount (d : Nat) := (reducedPairs d).length

/-- Integer-power versions of the two uniform estimates in section 17.
The lower input ranges over every exponent; the upper input needs only one. -/
def ReducedSizeLower : Prop := ∀ h : Nat, 2≤h → ∃ D : Nat, ∀ d : Nat, D≤d →
    SquarefreeNat d → (d%4=2 ∨ d%4=3) → d^(h-1)<(reducedCount d)^(2*h)

def MissedSizeUpper : Prop := ∃ h D : Nat, 2≤h ∧ ∀ d : Nat, D≤d →
    SquarefreeNat d → (d%4=2 ∨ d%4=3) → ¬TwoOnes d →
    (reducedCount d)^(2*h)≤d^(h-1)

private def LowerAt (h : Nat) : Prop := ∃ D : Nat, ∀ d : Nat, D≤d → SquarefreeNat d →
  (d%4=2 ∨ d%4=3) → d^(h-1)<(reducedCount d)^(2*h)

private def MissedAt (h : Nat) : Prop := ∃ D : Nat, ∀ d : Nat, D≤d → SquarefreeNat d →
  (d%4=2 ∨ d%4=3) → ¬TwoOnes d → (reducedCount d)^(2*h)≤d^(h-1)

private theorem statement_of_bounds_at {h : Nat} (lower : LowerAt h) (upper : MissedAt h) : Statement := by
  obtain ⟨D,H⟩ := upper
  obtain ⟨E,G⟩ := lower
  apply statement_of_word_hit
  refine ⟨max D E,fun d hd hf k _ _ _ rem => ?_⟩
  have := sq_mod_four k
  have mod4 : d%4=2 ∨ d%4=3 := by omega
  apply Classical.byContradiction
  intro miss
  have l := G d (by omega) hf mod4
  have u := H d (by omega) hf mod4 miss
  omega

theorem statement_of_size_bounds (lower : ReducedSizeLower) (upper : MissedSizeUpper) : Statement := by
  obtain ⟨h,D,hh,H⟩ := upper
  exact statement_of_bounds_at (lower h hh) ⟨D,H⟩

#print axioms close_pair_trace
#print axioms pair_trace_diagonal
#print axioms pair_commutator_det
#print axioms stable_index_divides
#print axioms mem_reducedPairs
#print axioms statement_of_size_bounds
/-- At each denominator A at most √d, the admissible centers P make one
complete residue system. This includes ramified prime factors of A. -/
theorem small_denominator_states {d k A P : Int} (hk : 0≤k) (lo : k^2<d)
    (hi : d<(k+1)^2) (ha : 0<A) (ak : A≤k) :
    (∃ Q : Int, CFReduced d A P Q) ↔ k-A<P ∧ P≤k ∧ A ∣ d-P^2 := by
  constructor
  · rintro ⟨Q,he,_,hq,l,r⟩
    have pos := Int.mul_pos ha hq
    have ap := Int.mul_pos ha (show 0<A+2*P-Q by omega)
    have ppos : 0<P := by omega
    have pk : P≤k := by
      by_cases h : P≤k
      · exact h
      · have := square_le (a := k+1) (k := P) (by omega) (by omega)
        omega
    by_cases lt : k-A<P
    · exact ⟨lt,pk,Q,by omega⟩
    · have := square_le (a := A+P) (k := k) (by omega) (by omega)
      grind
  · rintro ⟨l,r,⟨Q,e⟩⟩
    have ps := square_le (a := P) (k := k) (by omega) r
    have minus := square_le (a := A-P) (k := k) (by omega) (by omega)
    have plus := square_le (a := k+1) (k := A+P) (by omega) (by omega)
    have pos (x : Int) (hx : 0<A*x) : 0<x := Int.pos_of_mul_pos_right hx (by omega)
    have qa := pos Q (by omega)
    have a := pos (A+2*P-Q) (by grind)
    have b := pos (Q+2*P-A) (by grind)
    exact ⟨Q,by unfold CFReduced; omega⟩

theorem root_to_reduced {d k A b : Int} (hk : 0≤k) (lo : k^2<d) (hi : d<(k+1)^2)
    (ha : 0<A) (ak : A≤k) (root : A ∣ d-b^2) :
    ∃ Q : Int, CFReduced d A (k-(k-b)%A) Q := by
  apply (small_denominator_states hk lo hi ha ak).mpr
  have l := Int.emod_nonneg (k-b) (show A≠0 by omega)
  have r := Int.emod_lt_of_pos (k-b) ha
  have e := Int.emod_add_mul_ediv (k-b) A
  obtain ⟨w,hw⟩ := root
  exact ⟨by omega,by omega,w-((k-b)/A)*(k-(k-b)%A+b),by grind⟩

/-- The eigenline of the companion matrix modulo t with primitive generator
(u,v) is generated by (z,1); the eigenvalue is a square root of d. -/
theorem companion_eigenline {d t u v z i j : Int} (primitive : i*u+j*v=1)
    (h₁ : t ∣ d*v-z*u) (h₂ : t ∣ u-z*v) :
    t ∣ d-z^2 ∧ ∃ w : Int, t ∣ v*w-1 := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  have eq : (i*z+j)*v=1-t*(i*b) := by grind
  have ev : (d-z^2)*v=t*(a+z*b) := by grind
  refine ⟨⟨(a+z*b)*(i*z+j)+(d-z^2)*(i*b),?_⟩,⟨i*z+j,-i*b,by grind⟩⟩
  calc d-z^2 = (d-z^2)*((i*z+j)*v+t*(i*b)) := by rw [eq]; grind
       _ = ((d-z^2)*v)*(i*z+j)+(d-z^2)*t*(i*b) := by grind
       _ = _ := by rw [ev]; grind

private def squareSum : List Int → Int
  | [] => 0
  | a::l => a^2 + squareSum l

private theorem sum_shift_sq_nonneg (w : Int) (xs : List Int) :
    0≤squareSum xs-2*w*xs.sum+(xs.length : Int)*w^2 := by
  induction xs with
  | nil => simp [squareSum]
  | cons x l ih =>
    have := sq_nonneg' (x-w)
    simp only [squareSum,List.sum_cons,List.length_cons,Int.natCast_succ]
    grind

/-- Cauchy's bound in terms of ordered off-diagonal pairs in occupied boxes. -/
theorem box_collision_bound (sizes : List Int) (R U : Int)
    (total : sizes.sum=R) (off : squareSum sizes-R≤U) :
    R^2≤(sizes.length : Int)*(R+U) := by
  have cauchy (xs : List Int) : xs.sum^2≤(xs.length : Int)*squareSum xs := by
    induction xs with
    | nil => decide
    | cons x l ih =>
      have := sum_shift_sq_nonneg x l
      simp only [List.sum_cons,List.length_cons,Int.natCast_succ,squareSum]
      grind
  have := cauchy sizes
  have ht := Int.mul_le_mul_of_nonneg_left (show squareSum sizes≤R+U by omega)
    (show 0≤(sizes.length : Int) by omega)
  grind

#print axioms reducedPairs_nodup
#print axioms small_denominator_states
#print axioms root_to_reduced
#print axioms companion_eigenline
#print axioms box_collision_bound

/-- In a companion basis, clearing a common denominator leaves these two
linear equations for a conjugator (x,d*y;y,x). -/
theorem companion_pair_conjugacy {d u v w U V W : Int} (ns : ¬∃ z : Int, z^2=d)
    (norm : u^2+v*w=U^2+V*W) (trace : v+d*w=V+d*W) :
    ∃ x y : Int, x^2-d*y^2≠0 ∧
      (u-U)*x+(v-d*W)*y=0 ∧ (w-W)*x-(u+U)*y=0 := by
  have invertible (x y : Int) (hn : x≠0 ∨ y≠0) : x^2-d*y^2≠0 := by
    intro e
    by_cases h : y=0
    · have := sq_pos' (show x≠0 by omega)
      grind
    · exact ns (square_ratio_integral (u := x) h (by omega))
  have elim : v*w-V*W=(v-d*W)*(w-W) := by grind
  by_cases h : u+U≠0 ∨ w-W≠0
  · exact ⟨u+U,w-W,invertible _ _ h,by grind,by grind⟩
  by_cases g : v-d*W≠0 ∨ U-u≠0
  · exact ⟨v-d*W,U-u,invertible _ _ g,by grind,by grind⟩
  · exact ⟨1,0,by grind,by grind,by grind⟩

private structure PairMatrix where
  a : Int
  b : Int
  c : Int
  e : Int
deriving DecidableEq

private def pmul (u v : PairMatrix) : PairMatrix :=
  ⟨u.a*v.a+u.b*v.c,u.a*v.b+u.b*v.e,u.c*v.a+u.e*v.c,u.c*v.b+u.e*v.e⟩

private def pdet (u : PairMatrix) := u.a*u.e-u.b*u.c
private def adj (u : PairMatrix) : PairMatrix := ⟨u.e,-u.b,-u.c,u.a⟩
private def pscale (z : Int) (u : PairMatrix) : PairMatrix := ⟨z*u.a,z*u.b,z*u.c,z*u.e⟩
private def packetMatrix (A P Q : Int) : PairMatrix := ⟨P,Q,A,-P⟩
private def companionBasis (A P : Int) : PairMatrix := ⟨1,P,0,A⟩

private theorem det_mul (x y : PairMatrix) : pdet (pmul x y)=pdet x*pdet y := by
  dsimp [pdet,pmul]; grind

private theorem pmul_assoc (x y z : PairMatrix) : pmul (pmul x y) z=pmul x (pmul y z) := by
  cases x; cases y; cases z; simp [pmul]; grind

private theorem transfer_basis {F G f g T t S : PairMatrix} 
    (first : pmul F T=pmul T f) (last : pmul (adj t) G=pmul g (adj t))
    (same : pmul f S=pmul S g) :
    pmul F (pmul (pmul T S) (adj t))=pmul (pmul (pmul T S) (adj t)) G := by
  rw [pmul_assoc,←pmul_assoc F T,first,pmul_assoc,←pmul_assoc f S,same,
    pmul_assoc S g,←last,←pmul_assoc S,←pmul_assoc T,←pmul_assoc T]

private theorem cancel_scaled_intertwiner {F G S : PairMatrix} {h : Int} (nz : h≠0)
    (eq : pmul (pscale h F) S=pmul S (pscale h G)) : pmul F S=pmul S G := by
  cases F; cases G; cases S
  simp only [pscale,pmul,PairMatrix.mk.injEq] at *
  obtain ⟨e₁,e₂,e₃,e₄⟩ := eq
  refine ⟨?_,?_,?_,?_⟩ <;> apply Int.eq_of_mul_eq_mul_left nz <;> grind

private theorem companion_transfer {u v w U V W d x z : Int}
    (tr : v+d*w=V+d*W) (e₁ : (u-U)*x+(v-d*W)*z=0) (e₂ : (w-W)*x-(u+U)*z=0) :
    pmul (packetMatrix w u v) ⟨x,d*z,z,x⟩=pmul ⟨x,d*z,z,x⟩ (packetMatrix W U V) := by
  have mul := congrArg (fun n : Int => d*n) e₂
  have t1 := congrArg (fun n : Int => x*n) tr
  have t2 := congrArg (fun n : Int => z*n) tr
  simp only [pmul,packetMatrix,PairMatrix.mk.injEq]
  grind

/-- Ordered integral matrix pairs of equal discriminant and mixed trace
are simultaneously conjugate over the rationals. The conjugator is supplied
as an integral matrix of nonzero determinant. -/
theorem pair_rational_conjugacy {d A P Q a p q B Y C b y c : Int}
    (ns : ¬∃ z : Int, z^2=d) (nA : A≠0) (nB : B≠0)
    (f : P^2+A*Q=d) (g : p^2+a*q=d) (f' : Y^2+B*C=d) (g' : y^2+b*c=d)
    (mix : pairTrace A P Q a p q=pairTrace B Y C b y c) :
    ∃ i j k l : Int, i*l-j*k≠0 ∧
      P*i+Q*k=i*Y+j*B ∧ P*j+Q*l=i*C-j*Y ∧ A*i-P*k=k*Y+l*B ∧ A*j-P*l=k*C-l*Y ∧
      p*i+q*k=i*y+j*b ∧ p*j+q*l=i*c-j*y ∧ a*i-p*k=k*y+l*b ∧ a*j-p*l=k*c-l*y := by
  let F := packetMatrix A P Q
  let G := packetMatrix B Y C
  let N := packetMatrix a p q
  let L := packetMatrix b y c
  let T := companionBasis A P
  let t := companionBasis B Y
  let J : PairMatrix := ⟨0,d,1,0⟩
  let h := A*B
  have nz : h≠0 := Int.mul_ne_zero nA nB
  let u := B*(A*p-a*P)
  let v := B*(2*A*p*P+A^2*q-a*P^2)
  let w := B*a
  let U := A*(B*y-b*Y)
  let V := A*(2*B*y*Y+B^2*c-b*Y^2)
  let W := A*b
  have tr : v+d*w=V+d*W := by
    calc v+d*w = h*(pairTrace A P Q a p q) := by dsimp [v,w,h,pairTrace]; rw [←f]; grind
         _ = h*(pairTrace B Y C b y c) := by rw [mix]
         _ = V+d*W := by dsimp [V,W,h,pairTrace]; rw [←f']; grind
  obtain ⟨x,z,nd,e₁,e₂⟩ := companion_pair_conjugacy (d := d) (u := u) (v := v) (w := w)
    (U := U) (V := V) (W := W) ns (by dsimp [u,v,w,U,V,W]; grind)
    tr
  let S : PairMatrix := ⟨x,d*z,z,x⟩
  let H := pmul (pmul T S) (adj t)
  have first : pmul F H=pmul H G := by
    apply transfer_basis (f := J) (g := J)
    all_goals simp [F,G,T,t,S,J,adj,companionBasis,packetMatrix,pmul] <;> grind
  have second : pmul N H=pmul H L := by
    apply cancel_scaled_intertwiner (h := h) nz
    apply transfer_basis (f := packetMatrix w u v) (g := packetMatrix W U V)
    · simp [h,N,T,w,u,v,packetMatrix,companionBasis,pmul,pscale]; grind
    · simp [h,L,t,W,U,V,packetMatrix,companionBasis,pmul,pscale,adj]; grind
    · exact companion_transfer tr e₁ e₂
  have det : pdet H≠0 := by
    dsimp only [H]; rw [det_mul,det_mul]
    exact Int.mul_ne_zero (Int.mul_ne_zero (by simpa [T,companionBasis,pdet] using nA)
      (by dsimp [S,pdet]; grind)) (by simpa [t,adj,companionBasis,pdet] using nB)
  refine ⟨H.a,H.b,H.c,H.e,det,?_⟩
  have extract (Z z : PairMatrix) (e : pmul Z H=pmul H z) :=
    And.intro (congrArg PairMatrix.a e) (And.intro (congrArg PairMatrix.b e)
      (And.intro (congrArg PairMatrix.c e) (congrArg PairMatrix.e e)))
  have e := extract _ _ first
  have e' := extract _ _ second
  dsimp [F,G,N,L,packetMatrix,pmul] at e e'
  grind

/-- After appending 11, denominators q,r become 2q+r,q+r. In reciprocal
lengths this inequality guarantees loss of at least one eighth. -/
theorem forbidden_cylinder_fraction {q r : Int} (hq : 0<q) (hr : 0≤r) (le : r≤q) :
    (2*q+r)*(3*q+2*r)≤8*q*(q+r) := by
  have a := Int.mul_nonneg (show 0≤q-r by omega) (show 0≤q+r by omega)
  have b := Int.mul_nonneg (show 0≤q by omega) hr
  grind

theorem forbidden_block_constants : 32*(7:Nat)^32<8^32 ∧ 3^64<(8:Nat)^63 := by decide

#print axioms forbidden_cylinder_fraction
#print axioms forbidden_block_constants
#print axioms companion_pair_conjugacy
#print axioms pair_rational_conjugacy

def formValue (A P Q u v : Int) := A*u^2-2*P*u*v-Q*v^2
def formPolar (A P Q u v j l : Int) := A*u*j-P*(u*l+v*j)-Q*v*l

/-- A completed primitive vector records the modulus and its root, up to signs. -/
def CarriesRoot (n b A P Q u v : Int) : Prop := ∃ j l : Int,
    (u*l-v*j)^2=1 ∧ (formValue A P Q u v)^2=n^2 ∧ (formPolar A P Q u v j l)^2=b^2

private theorem carry_translation {n b A P Q u v : Int} (c : CarriesRoot n b A P Q u v) (s : Int) :
    CarriesRoot n b A (P+A*s) (Q-2*P*s-A*s^2) (u+s*v) v := by
  obtain ⟨j,l,d,e,f⟩ := c
  refine ⟨j+s*l,l,?_,?_,?_⟩
  · rwa [show (u+s*v)*l-v*(j+s*l)=u*l-v*j by grind]
  · rwa [show formValue A (P+A*s) (Q-2*P*s-A*s^2) (u+s*v) v=formValue A P Q u v by unfold formValue; grind]
  · rwa [show formPolar A (P+A*s) (Q-2*P*s-A*s^2) (u+s*v) v (j+s*l) l=formPolar A P Q u v j l by unfold formPolar; grind]

private theorem carry_rotate {n b A P Q u v : Int} (c : CarriesRoot n b A P Q u v) :
    CarriesRoot n b Q P A v (-u) := by
  obtain ⟨j,l,d,e,f⟩ := c
  refine ⟨l,-j,?_,?_,?_⟩
  · grind
  · rwa [show formValue Q P A v (-u)= -formValue A P Q u v by unfold formValue; grind,show (-formValue A P Q u v)^2=(formValue A P Q u v)^2 by grind]
  · rwa [show formPolar Q P A v (-u) l (-j)= -formPolar A P Q u v j l by unfold formPolar; grind,show (-formPolar A P Q u v j l)^2=(formPolar A P Q u v j l)^2 by grind]

private theorem carry_swap {n b A P Q u v : Int} (c : CarriesRoot n b A P Q u v) :
    CarriesRoot n b (-Q) P (-A) v u := by
  obtain ⟨j,l,d,e,f⟩ := c
  refine ⟨l,j,by grind,?_,?_⟩
  · rwa [show formValue (-Q) P (-A) v u=formValue A P Q u v by unfold formValue; grind]
  · rwa [show formPolar (-Q) P (-A) v u l j=formPolar A P Q u v j l by unfold formPolar; grind]

private theorem carry_negative {n b A P Q u v : Int} (c : CarriesRoot n b A P Q u v) :
    CarriesRoot n b A P Q (-u) (-v) := by
  obtain ⟨j,l,d,e,f⟩ := c
  exact ⟨-j,-l,by grind,by dsimp [formValue] at *; grind,by dsimp [formPolar] at *; grind⟩

private theorem carry_forward {n b A P Q u v : Int} (c : CarriesRoot n b A P Q u v) (h : Int) :
    CarriesRoot n b (Q+2*h*P-h^2*A) (h*A-P) A v (u-h*v) := by
  obtain ⟨j,l,d,e,f⟩ := c
  refine ⟨l,j-h*l,?_,?_,?_⟩
  · grind
  · rwa [show formValue (Q+2*h*P-h^2*A) (h*A-P) A v (u-h*v)= -formValue A P Q u v by unfold formValue; grind,show (-formValue A P Q u v)^2=(formValue A P Q u v)^2 by grind]
  · rwa [show formPolar (Q+2*h*P-h^2*A) (h*A-P) A v (u-h*v) l (j-h*l)= -formPolar A P Q u v j l by unfold formPolar; grind,show (-formPolar A P Q u v j l)^2=(formPolar A P Q u v j l)^2 by grind]

private theorem nonsquare_between {d k t : Int} (hk : 0≤k) (lo : k^2<d) (hi : d<(k+1)^2) : t^2≠d := by
  by_cases s : -k≤t ∧ t≤k
  · have := square_le s.1 s.2; omega
  · by_cases h : k<t
    · have := square_le (a := k+1) (k := t) (by omega) (by omega); omega
    · have := square_le (a := k+1) (k := -t) (by omega) (by omega); grind

private theorem reduced_carrier {d k n b : Int} (hk : 0≤k) (lo : k^2<d) (hi : d<(k+1)^2)
    (A P Q u v : Int) (ha : 0<A) (det : P^2+A*Q=d) (c : CarriesRoot n b A P Q u v) :
    ∃ a p q U V : Int, CFReduced d a p q ∧ CarriesRoot n b a p q U V := by
  let s := (k-P)/A
  let p := P+A*s
  let q := Q-2*P*s-A*s^2
  have box : k-A<p ∧ p≤k := by
    have := Int.emod_lt_of_pos (k-P) ha
    have := Int.emod_nonneg (k-P) (by omega : A≠0)
    have := Int.emod_add_mul_ediv (k-P) A
    dsimp [p,s]; omega
  have det' : p^2+A*q=d := by dsimp [p,q]; grind
  have c' : CarriesRoot n b A p q (u+s*v) v := carry_translation c s
  by_cases small : A≤k
  · obtain ⟨w,hw⟩ := (small_denominator_states hk lo hi ha small).mpr
        ⟨box.1,box.2,q,by omega⟩
    have eq := hw.1
    have wq : w=q := Int.eq_of_mul_eq_mul_left (by omega : A≠0) (by omega)
    exact ⟨A,p,q,_,_,wq ▸ hw,c'⟩
  · have ds := square_le (a := k+1) (k := A) (by omega) (by omega)
    have ps := square_le (a := p) (k := A-1) (by omega) (by omega)
    have low : -A<q := by
      by_cases h : -A<q
      · exact h
      · have := Int.mul_le_mul_of_nonneg_left (show q≤ -A by omega) (show 0≤A by omega)
        have := sq_nonneg' k
        grind
    have top : q<A := by
      by_cases h : q<A
      · exact h
      · have := Int.mul_le_mul_of_nonneg_left (show A≤q by omega) (show 0≤A by omega)
        have := sq_nonneg' p
        grind
    have nz : q≠0 := by intro e; have := nonsquare_between (t := p) hk lo hi; grind
    by_cases pos : 0<q
    · exact reduced_carrier hk lo hi q p A v (-(u+s*v)) pos (by grind) (carry_rotate c')
    · exact reduced_carrier hk lo hi (-q) p (-A) v (u+s*v) (by omega) (by grind) (carry_swap c')
termination_by A.toNat
decreasing_by
  · change q.toNat<A.toNat; omega
  · change (-q).toNat<A.toNat; omega

private theorem digit_exists {d k A P Q : Int} (hk : 0≤k) (lo : k^2<d) (hi : d<(k+1)^2)
    (red : CFReduced d A P Q) :
    ∃ h : Int, h=(k+P)/A ∧ 1≤h ∧ h*A≤2*k ∧ cfEval A P Q h<0 ∧ 0<cfEval A P Q (h+1) := by
  obtain ⟨det,ha,hq,l,r⟩ := red
  have prod := Int.mul_pos ha hq
  have pk : P≤k := by
    by_cases h : P≤k
    · exact h
    · have := square_le (a := k+1) (k := P) (by omega) (by omega); omega
  have ap : A≤P+k := by
    by_cases h : A≤P+k
    · exact h
    · have := square_le (a := k+1) (k := A-P) (by omega) (by omega)
      have := Int.mul_pos ha (show 0<2*P+Q-A by omega)
      grind
  let h := (k+P)/A
  have hpos : 1≤h := (Int.le_ediv_iff_mul_le ha).mpr (by omega)
  have lb := Int.mul_ediv_self_le (x := k+P) (by omega : A≠0)
  have ub := Int.lt_mul_ediv_self_add (x := k+P) ha
  change A*h≤k+P at lb
  change k+P<A*h+A at ub
  have prod' := Int.mul_pos ha (show 0<h by omega)
  have lhs := square_le (a := A*h-P) (k := k) (by omega) (by omega)
  have rhs := square_le (a := k+1) (k := A*(h+1)-P) (by grind) (by grind)
  have low : A*cfEval A P Q h<0 := by dsimp [cfEval]; grind
  have top : 0<A*cfEval A P Q (h+1) := by dsimp [cfEval]; grind
  exact ⟨h,rfl,hpos,by grind,Int.neg_of_mul_neg_right low (by omega),Int.pos_of_mul_pos_right top (by omega)⟩

/-- The positive sector between consecutive basis directions. Allow the
horizontal axis separately for a carried first column on that axis. -/
def InDigitSector (k A P Q u v : Int) : Prop := 0≤u ∧ 0≤v ∧
    ∃ h : Int, h=(k+P)/A ∧ 1≤h ∧ h*A≤2*k ∧ cfEval A P Q h<0 ∧ 0<cfEval A P Q (h+1) ∧ (v=0 ∨ u≤h*v)

private theorem reduce_positive_vector {d k n b : Int} (hk : 0≤k) (lo : k^2<d) (hi : d<(k+1)^2)
    (A P Q u v : Int) (red : CFReduced d A P Q) (c : CarriesRoot n b A P Q u v) (hu : 0≤u) (hv : 0≤v) :
    ∃ a p q U V : Int, CFReduced d a p q ∧ CarriesRoot n b a p q U V ∧ InDigitSector k a p q U V := by
  obtain ⟨h,eh,hh,hA,l,r⟩ := digit_exists hk lo hi red
  by_cases stop : v=0 ∨ u≤h*v
  · exact ⟨A,P,Q,u,v,red,c,hu,hv,h,eh,hh,hA,l,r,stop⟩
  · have mult := Int.mul_pos (show 0<h by omega) (show 0<v by omega)
    exact reduce_positive_vector hk lo hi _ _ _ v (u-h*v) (cf_step red hh l r)
      (carry_forward c h) hv (by omega)
termination_by (u+v).toNat
decreasing_by omega

theorem modulus_to_reduced_sector {d k n b : Int} (hk : 0≤k) (lo : k^2<d) (hi : d<(k+1)^2)
    (hn : 0<n) (root : n ∣ d-b^2) :
    ∃ a p q U V : Int, CFReduced d a p q ∧ CarriesRoot n b a p q U V ∧ InDigitSector k a p q U V := by
  obtain ⟨t,ht⟩ := root
  have init : CarriesRoot n b n b t 1 0 := ⟨0,1,by decide,by simp [formValue],by dsimp [formPolar]; grind⟩
  obtain ⟨A,P,Q,u,v,r,c⟩ := reduced_carrier hk lo hi n b t 1 0 hn (by omega) init
  have swap : CFReduced d Q P A := by
    obtain ⟨eq,ha,hq,l,r'⟩ := r
    exact ⟨by grind,hq,ha,by omega,by omega⟩
  by_cases hu : 0≤u <;> by_cases hv : 0≤v
  · exact reduce_positive_vector hk lo hi _ _ _ u v r c hu hv
  · exact reduce_positive_vector hk lo hi _ _ _ (-v) u swap (by simpa using carry_negative (carry_rotate c)) (by omega) hu
  · exact reduce_positive_vector hk lo hi _ _ _ v (-u) swap (carry_rotate c) hv (by omega)
  · exact reduce_positive_vector hk lo hi _ _ _ (-u) (-v) r (carry_negative c) (by omega) (by omega)


private theorem eq_or_neg_of_sq {a b : Int} (e : a^2=b^2) : a=b ∨ a= -b := by
  have h : (a-b)*(a+b)=0 := by grind
  rcases Int.mul_eq_zero.mp h with h|h <;> omega

def OrientedCarry (n b A P Q u v : Int) (tag : Bool) : Prop := ∃ j l : Int,
  u*l-v*j=1 ∧ (formValue A P Q u v)^2=n^2 ∧ formPolar A P Q u v j l=(if tag then -b else b)

private theorem carry_orient {n b A P Q u v : Int} (c : CarriesRoot n b A P Q u v) :
    ∃ tag, OrientedCarry n b A P Q u v tag := by
  obtain ⟨j,l,det,e,f⟩ := c
  have pick {j l : Int} (det : u*l-v*j=1) (f : (formPolar A P Q u v j l)^2=b^2) :
      ∃ tag, OrientedCarry n b A P Q u v tag := by
    rcases eq_or_neg_of_sq f with h|h
    · exact ⟨false,j,l,det,e,h⟩
    · exact ⟨true,j,l,det,e,h⟩
  rcases eq_or_neg_of_sq (b := 1) (by simpa using det) with h|h
  · exact pick h f
  · apply pick (j := -j) (l := -l) (by grind)
    rw [show formPolar A P Q u v (-j) (-l)= -formPolar A P Q u v j l by unfold formPolar; grind]
    grind

theorem oriented_carry_injective {n m b c A P Q u v : Int} {tag : Bool}
    (hb : 0≤b ∧ b<n) (hc : 0≤c ∧ c<m)
    (f : OrientedCarry n b A P Q u v tag) (g : OrientedCarry m c A P Q u v tag) :
    n=m ∧ b=c := by
  obtain ⟨j,l,det,e,h⟩ := f
  obtain ⟨j',l',det',e',h'⟩ := g
  have mn := eq_or_neg_of_sq (e.symm.trans e')
  have eq : n=m := by omega
  subst m
  have id : (u*l'-v*j')*formPolar A P Q u v j l-(u*l-v*j)*formPolar A P Q u v j' l' =
      (l'*j-l*j')*formValue A P Q u v := by unfold formPolar formValue; grind
  rw [det,det',h,h'] at id
  have dvd : n ∣ b-c := by
    rcases eq_or_neg_of_sq e with s|s <;> cases tag <;> simp at id <;> rw [s] at id
    all_goals first | exact ⟨l'*j-l*j',by grind⟩ | exact ⟨l*j'-l'*j,by grind⟩
  have rem := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp dvd)
  rw [Int.emod_eq_of_lt hb.1 hb.2,Int.emod_eq_of_lt hc.1 hc.2] at rem
  exact ⟨rfl,rem⟩

private theorem sector_negative {A P Q u v h : Int} (ha : 0<A) (hq : 0<Q)
    (hh : 0<h) (neg : cfEval A P Q h<0) (hu : 0≤u) (hv : 0<v) (cone : u≤h*v) :
    v^2≤ -formValue A P Q u v := by
  have z := Int.mul_nonneg (show 0≤h*v-u by omega) (show 0≤Q-1 by omega)
  have y := Int.mul_nonneg hu (show 0≤ -cfEval A P Q h-1 by omega)
  have x := Int.mul_nonneg (show 0≤A*u by exact Int.mul_nonneg (by omega) hu) (show 0≤h*v-u by omega)
  have t := Int.mul_nonneg (show 0≤v by omega) (Int.add_nonneg z y)
  -- h*(-F-v²) = v*((hv-u)*(Q-1)+u*(-F(h,1)-1))+h*A*u*(hv-u).
  have w := Int.mul_nonneg (show 0≤h by omega) x
  apply (Int.mul_le_mul_left hh).mp
  dsimp [formValue,cfEval] at *
  grind

private theorem sector_axis {n b A P Q u : Int} (c : CarriesRoot n b A P Q u 0) (hu : 0≤u) : u=1 := by
  obtain ⟨j,l,e,_,_⟩ := c
  have d : u ∣ (1 : Int) := by
    rcases eq_or_neg_of_sq (b := 1) (by simpa using e) with h|h
    · exact ⟨l,by grind⟩
    · exact ⟨-l,by grind⟩
  exact Int.eq_one_of_dvd_one hu d

private def digitAt (k A P : Int) := (k+P)/A
private def shellScale (T : Int) (i : Nat) := T*(2:Int)^i

/-- j=0 handles the axis, j=1 the small rows, j=i+2 a dyadic shell. -/
private def SectorCode (_d k T A P Q u v : Int) (j : Nat) (side : Bool) (z : Int) : Prop :=
  (j=0 ∧ u=1 ∧ v=0 ∧ z=0) ∨
  (j=1 ∧ 0<v ∧ u≤digitAt k A P*v ∧ z=digitAt k A P*v^2+u) ∨
  ∃ i, j=i+2 ∧
    let V := shellScale T i
    let Y := -formValue A P Q u v
    V≤v ∧ v<2*V ∧ 4*A*T^2<v^2 ∧ side=decide (0≤A*u-P*v) ∧
    z=v-V+V*(Y/(k*V))

private theorem dyadic_shell {T v k : Int} (ht : 1≤T) (low : T≤v) (up : v<(k+1)*T) :
    ∃ i : Nat, i≤k.toNat.log2 ∧ shellScale T i≤v ∧ v<2*shellScale T i := by
  let w := v/T
  have wp : 1≤w := (Int.le_ediv_iff_mul_le (by omega : 0<T)).mpr (by omega)
  have wk : w≤k := by have := (Int.ediv_lt_iff_lt_mul (by omega : 0<T)).mpr up; omega
  let i := w.toNat.log2
  have l := Nat.log2_self_le (by omega : w.toNat≠0)
  have u := Nat.lt_log2_self (n := w.toNat)
  change 2^i≤w.toNat at l
  change w.toNat<2^(i+1) at u
  have ki := (Nat.le_log2 (by omega : k.toNat≠0)).mpr (show 2^i≤k.toNat by omega)
  have l' : (2:Int)^i≤w := by
    have := Int.ofNat_le.mpr l
    simpa [Int.natCast_pow,Int.toNat_of_nonneg (by omega : 0≤w)] using this
  have u' : w<(2:Int)^(i+1) := by
    have := Int.ofNat_lt.mpr u
    simpa [Int.natCast_pow,Int.toNat_of_nonneg (by omega : 0≤w)] using this
  have a := (Int.le_ediv_iff_mul_le (by omega : 0<T)).mp l'
  have b := Int.lt_mul_of_ediv_lt (by omega : 0<T) u'
  rw [Int.pow_succ] at b
  exact ⟨i,ki,by dsimp [shellScale]; grind,by dsimp [shellScale]; grind⟩

private theorem sector_encode {d k T n b A P Q u v : Int} (hk : 1≤k) (_lo : k^2<d)
    (hi : d<(k+1)^2) (ht : 1≤T) (hn : 0<n) (hX : n≤d*T^2)
    (red : CFReduced d A P Q) (c : CarriesRoot n b A P Q u v) (cone : InDigitSector k A P Q u v) :
    ∃ j side z, j<k.toNat.log2+3 ∧ 0≤z ∧ z<32*(k*T^2) ∧ SectorCode d k T A P Q u v j side z := by
  obtain ⟨hu,hv,h,eh,hh,cap,neg,_,stop⟩ := cone
  have ha := red.2.1
  have hq := red.2.2.1
  have ts := Int.mul_pos (show 0<k by omega) (Int.pow_pos (by omega : 0<T) (m := 2))
  rcases stop with eq|lim
  · subst v
    exact ⟨0,false,0,by omega,by omega,by omega,Or.inl ⟨rfl,sector_axis c hu,rfl,rfl⟩⟩
  by_cases zero : v=0
  · subst v
    exact ⟨0,false,0,by omega,by omega,by omega,Or.inl ⟨rfl,sector_axis c hu,rfl,rfl⟩⟩
  have posv : 0<v := by omega
  have val := sector_negative ha hq (by omega) neg hu posv lim
  obtain ⟨_,_,_,e,_⟩ := c
  have value := eq_or_neg_of_sq e
  have sqv := Int.pow_pos (m := 2) posv
  have fn : -formValue A P Q u v=n := by omega
  by_cases small : v^2≤4*A*T^2
  · have sh := Int.mul_le_mul_of_nonneg_left small (show 0≤h by omega)
    have t := Int.mul_le_mul_of_nonneg_right cap (show 0≤T^2 by have := sq_nonneg' T; omega)
    have b := Int.mul_nonneg (show 0≤h*v by exact Int.mul_nonneg (by omega) hv) (show 0≤v-1 by omega)
    have pos := Int.mul_nonneg (show 0≤h by omega) (sq_nonneg' v)
    change h=(k+P)/A at eh
    have dig : digitAt k A P=h := eh.symm
    refine ⟨1,false,h*v^2+u,by omega,by omega,by grind,Or.inr (Or.inl ⟨rfl,posv,by simpa only [dig] using lim,by rw [dig]⟩)⟩
  · have low : T≤v := by
      by_cases l : T≤v
      · exact l
      · have := square_le (a := v) (k := T) (by omega) (by omega)
        have := Int.mul_le_mul_of_nonneg_right (show 1≤4*A by omega) (sq_nonneg' T)
        grind
    have top : v<(k+1)*T := by
      by_cases l : v<(k+1)*T
      · exact l
      · have := square_le (a := (k+1)*T) (k := v) (by have := Int.mul_pos (show 0<k+1 by omega) (show 0<T by omega); omega) (by omega)
        have := Int.mul_lt_mul_of_pos_right hi (Int.pow_pos (m := 2) (show 0<T by omega))
        grind
    obtain ⟨i,ik,lv,uv⟩ := dyadic_shell ht low top
    let V := shellScale T i
    have vp : 0<V := Int.mul_pos (by omega) (Int.pow_pos (by decide : (0:Int)<2))
    have den := Int.mul_pos (show 0<k by omega) vp
    have t := Int.ediv_nonneg (show 0≤n by omega) (show 0≤k*V by omega)
    have qbound := Int.mul_ediv_self_le (x := n) (by omega : k*V≠0)
    have ds : d≤4*k^2 := by
      have := square_le (a := k+1) (k := 2*k) (by omega) (by omega)
      grind
    have nb := Int.mul_le_mul_of_nonneg_right ds (sq_nonneg' T)
    have quot : V*(n/(k*V))≤4*k*T^2 := (Int.mul_le_mul_left (by omega : 0<k)).mp (by grind)
    have vt : v≤2*k*T^2 := by
      have x := Int.mul_nonneg (show 0≤k*T by exact Int.mul_nonneg (by omega) (by omega)) (show 0≤T-1 by omega)
      have y := Int.mul_le_mul_of_nonneg_right (show k+1≤2*k by omega) (show 0≤T by omega)
      grind
    have lp := Int.mul_nonneg (show 0≤V by omega) t
    change V≤v at lv
    refine ⟨i+2,decide (0≤A*u-P*v),v-V+V*(n/(k*V)),by omega,by omega,by grind,?_⟩
    exact Or.inr (Or.inr ⟨i,rfl,lv,uv,by omega,rfl,by rw [fn]⟩)

private theorem small_row_separates {h u v U V : Int} (hh : 0<h)
    (hv : 0<v) (l : u≤h*v) (z : 0≤U) (ord : v<V) : h*v^2+u<h*V^2+U := by
  have b := square_le (a := v+1) (k := V) (by omega) (by omega)
  have := Int.mul_le_mul_of_nonneg_left b (show 0≤h by omega)
  have := Int.mul_pos hh hv
  grind

private theorem large_row_derivative {d k T A P Q u v : Int} (_hk : 1≤k) (lo : k^2<d)
    (red : CFReduced d A P Q) (vpos : 0<v) (large : 4*A*T^2<v^2)
    (bound : -formValue A P Q u v≤d*T^2) :
    k*v≤2*(A*u-P*v) ∨ 2*(A*u-P*v)≤ -(k*v) := by
  have he := red.1
  have a := Int.mul_le_mul_of_nonneg_left bound (show 0≤A by have := red.2.1; omega)
  have b := Int.mul_lt_mul_of_pos_left large (show 0<d by have := sq_nonneg' k; omega)
  have c := Int.mul_lt_mul_of_pos_right lo (Int.pow_pos (m := 2) vpos)
  have id : (A*u-P*v)^2=d*v^2+A*formValue A P Q u v := by rw [←he]; unfold formValue; grind
  have pos := Int.mul_pos (show 0<d by have := sq_nonneg' k; omega) (Int.pow_pos (m := 2) vpos)
  have e : (k*v)^2 < (2*(A*u-P*v))^2 := by
    rw [show (2*(A*u-P*v))^2=4*(A*u-P*v)^2 by grind,id]
    grind only
  by_cases sol : k*v≤2*(A*u-P*v)
  · exact Or.inl sol
  · by_cases neg : 2*(A*u-P*v)≤ -(k*v)
    · exact Or.inr neg
    · have := square_le (a := 2*(A*u-P*v)) (k := k*v) (by omega) (by omega)
      omega

private theorem row_value_gap {A P Q u U v K : Int} (pos : 0<K) (lt : u<U)
    (large : K≤2*(A*u-P*v) ∨ 2*(A*u-P*v)≤ -K)
    (large' : K≤2*(A*U-P*v) ∨ 2*(A*U-P*v)≤ -K)
    (side : (0≤A*u-P*v) ↔ (0≤A*U-P*v)) :
    K≤formValue A P Q U v-formValue A P Q u v ∨ K≤formValue A P Q u v-formValue A P Q U v := by
  let w := A*u-P*v+(A*U-P*v)
  have id : formValue A P Q U v-formValue A P Q u v=(U-u)*w := by dsimp [formValue,w]; grind
  rw [id]
  by_cases h : K≤w
  · left
    have := Int.mul_nonneg (show 0≤U-u-1 by omega) (show 0≤w by omega)
    grind
  · right
    have hw : w≤ -K := by dsimp [w] at *; omega
    have := Int.mul_nonneg (show 0≤U-u-1 by omega) (show 0≤ -w by omega)
    grind

private theorem interval_code_inj {V v v' y y' : Int} (h : 0<V)
    (l : V≤v ∧ v<2*V) (r : V≤v' ∧ v'<2*V)
    (eq : v-V+V*y=v'-V+V*y') : v=v' ∧ y=y' := by
  have div (x z : Int) (b : V≤x ∧ x<2*V) : (x-V+V*z)/V=z := by
    rw [Int.add_mul_ediv_left _ _ (by omega : V≠0),Int.ediv_eq_zero_of_lt (by omega) (by omega)]; omega
  have e := congrArg (fun x : Int => x/V) eq
  change (v-V+V*y)/V=(v'-V+V*y')/V at e
  rw [div _ _ l,div _ _ r] at e
  exact ⟨by grind,e⟩

private theorem sector_code_inj {d k T A P Q u v U V z : Int} {j : Nat} {side : Bool}
    (hk : 1≤k) (lo : k^2<d) (ht : 1≤T) (red : CFReduced d A P Q)
    (a : 0≤u) (b : 0≤U) (digit : 0<digitAt k A P)
    (h₁ : -formValue A P Q u v≤d*T^2) (h₂ : -formValue A P Q U V≤d*T^2)
    (c : SectorCode d k T A P Q u v j side z) (c' : SectorCode d k T A P Q U V j side z) :
    u=U ∧ v=V := by
  rcases c with ⟨eq,hu,hv,_⟩|⟨eq,hv,lim,ez⟩|⟨i,eq,l,r,large,sgn,ez⟩ <;>
    rcases c' with ⟨eq',hU,hV,_⟩|⟨eq',hV,lim',ez'⟩|⟨i',eq',l',r',large',sgn',ez'⟩ <;> try omega
  · have ev : v=V := by
      by_cases x : v<V
      · have := small_row_separates digit hv lim b x; omega
      by_cases y : V<v
      · have := small_row_separates digit hV lim' a y; omega
      omega
    subst V; exact ⟨by omega,rfl⟩
  · have same : i=i' := by omega
    subst i'
    let B := shellScale T i
    have Bp : 0<B := Int.mul_pos (by omega) (Int.pow_pos (by decide : (0:Int)<2))
    have nz := Int.mul_pos (show 0<k by omega) Bp
    obtain ⟨ev,e⟩ := interval_code_inj Bp ⟨l,r⟩ ⟨l',r'⟩ (ez.symm.trans ez')
    subst V
    let y := -formValue A P Q u v
    let y' := -formValue A P Q U v
    change y/(k*B)=y'/(k*B) at e
    have lm := Int.mul_ediv_self_le (x := y) (by omega : k*B≠0)
    have rm := Int.lt_mul_ediv_self_add (x := y) nz
    have ln := Int.mul_ediv_self_le (x := y') (by omega : k*B≠0)
    have rn := Int.lt_mul_ediv_self_add (x := y') nz
    rw [←e] at ln rn
    change B≤v at l
    have kv := Int.mul_le_mul_of_nonneg_left l (show 0≤k by omega)
    have kp : 0<k*v := by omega
    have der := large_row_derivative hk lo red (by omega) large h₁
    have der' := large_row_derivative hk lo red (by omega) large' h₂
    have sign : (0≤A*u-P*v) ↔ (0≤A*U-P*v) := by
      simpa using (sgn.symm.trans sgn')
    by_cases lt : u<U
    · have := row_value_gap (Q := Q) kp lt der der' sign
      dsimp [y,y'] at *; omega
    by_cases gt : U<u
    · have := row_value_gap (Q := Q) kp gt der' der sign.symm
      dsimp [y,y'] at *; omega
    omega

/-- All roots, with their moduli; every b in this table is the least
nonnegative representative. -/
def rootTable (d X : Nat) : List (Nat × Nat) :=
  (List.range (X+1)).flatMap fun n =>
    (((List.range n).filter fun (b : Nat) => decide ((n : Int) ∣ (d : Int)-(b : Int)^2)).map fun b => (n,b))

private theorem mem_rootTable {d X n b : Nat} :
    (n,b) ∈ rootTable d X ↔ n≤X ∧ b<n ∧ (n : Int) ∣ (d : Int)-(b : Int)^2 := by
  simp [rootTable,List.mem_flatMap,List.mem_map,List.mem_filter,Nat.lt_succ_iff]

private theorem rootTable_nodup (d X : Nat) : (rootTable d X).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    exact (List.Pairwise.filter _ (List.nodup_range (n := a))).imp (fun h e => h (congrArg Prod.snd e))
  · apply (List.nodup_range (n := X+1)).imp
    intro a b ne x hx y hy eq
    obtain ⟨u,_,eu⟩ := List.mem_map.mp hx
    obtain ⟨v,_,ev⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst (eu.trans (eq.trans ev.symm)))

private def cartRows (a : List α) (b : List β) : List (α × β) := a.flatMap fun x => b.map (x,·)

private theorem cart_mem {a : List α} {b : List β} {x : α} {y : β} :
    (x,y) ∈ cartRows a b ↔ x ∈ a ∧ y ∈ b := by simp [cartRows,List.mem_flatMap,List.mem_map]

private theorem cart_len (a : List α) (b : List β) : (cartRows a b).length=a.length*b.length := by
  induction a with
  | nil => simp [cartRows]
  | cons x a ih => change ((b.map (x,·))++cartRows a b).length=_; simp [ih,Nat.succ_mul,Nat.add_comm]

private abbrev RootSlot := (Nat × Nat) × Nat × Bool × Bool × Nat

private def rootSlots (d k T : Nat) : List RootSlot := cartRows (reducedPairs d)
  (cartRows (List.range (k.log2+3)) (cartRows [false,true] (cartRows [false,true] (List.range (32*(k*T^2))))))

private def Fits (d k T : Nat) (r : Nat × Nat) (s : RootSlot) : Prop :=
  let ((a,p),j,side,tag,z) := s
  ∃ Q u v : Int, CFReduced d a p Q ∧ OrientedCarry r.1 r.2 a p Q u v tag ∧
    InDigitSector k a p Q u v ∧ SectorCode d k T a p Q u v j side z

private theorem root_has_slot {d k T n b : Nat} (hk : 1≤k) (lo : (k : Int)^2<d)
    (hi : (d : Int)<((k : Int)+1)^2) (ht : 1≤T) (r : (n,b)∈rootTable d (d*T^2)) :
    ∃ s, s∈rootSlots d k T ∧ Fits d k T (n,b) s := by
  obtain ⟨lim,bn,rt⟩ := mem_rootTable.mp r
  obtain ⟨a,p,q,u,v,red,c,sec⟩ := modulus_to_reduced_sector (by omega) lo hi (by omega) rt
  have X : (n:Int)≤(d:Int)*(T:Int)^2 := by simpa using (Int.ofNat_le.mpr lim)
  obtain ⟨j,side,z,jb,zl,zu,cod⟩ := sector_encode (by omega) lo hi (by omega) (by omega) X red c sec
  obtain ⟨tag,oc⟩ := carry_orient c
  obtain ⟨_,ha,_,pl,pu⟩ := (show CFReduced d a p q from red)
  have aa : (a.toNat:Int)=a := Int.toNat_of_nonneg (by omega)
  have pp : (p.toNat:Int)=p := Int.toNat_of_nonneg (by omega)
  have zz : (z.toNat:Int)=z := Int.toNat_of_nonneg zl
  refine ⟨((a.toNat,p.toNat),j,side,tag,z.toNat),?_,?_⟩
  · simp only [rootSlots,cart_mem,List.mem_range,mem_reducedPairs,aa,pp]
    refine ⟨⟨q,red⟩,by simpa using jb,by cases side <;> simp,by cases tag <;> simp,?_⟩
    have bound : z<(32*(k*T^2):Nat) := by simpa using zu
    omega
  · dsimp [Fits]
    rw [aa,pp,zz]
    exact ⟨q,u,v,red,oc,sec,cod⟩

private theorem slot_unique {d k T n b m c : Nat} {s : RootSlot} (hk : 1≤k)
    (lo : (k : Int)^2<d) (ht : 1≤T)
    (r : (n,b)∈rootTable d (d*T^2)) (r' : (m,c)∈rootTable d (d*T^2))
    (h : Fits d k T (n,b) s) (h' : Fits d k T (m,c) s) : (n,b)=(m,c) := by
  obtain ⟨⟨a,p⟩,j,side,tag,z⟩ := s
  obtain ⟨q,u,v,red,car,sec,cod⟩ := h
  obtain ⟨q',U,V,red',car',sec',cod'⟩ := h'
  have eq : q=q' := Int.eq_of_mul_eq_mul_left (by have := red.2.1; omega : (a:Int)≠0)
    (by have := red.1; have := red'.1; omega)
  subst q'
  obtain ⟨nx,bn,_⟩ := mem_rootTable.mp r
  obtain ⟨mx,cm,_⟩ := mem_rootTable.mp r'
  have valBound {N b : Nat} {u v : Int} (f : OrientedCarry N b a p q u v tag) (lim : N≤d*T^2) :
      -formValue a p q u v≤(d:Int)*(T:Int)^2 := by
    obtain ⟨_,_,_,e,_⟩ := f
    have := eq_or_neg_of_sq e
    have X : (N:Int)≤(d:Int)*(T:Int)^2 := by simpa using (Int.ofNat_le.mpr lim)
    omega
  obtain ⟨hu,_,h,eh,hh,_⟩ := sec
  obtain ⟨eu,ev⟩ := sector_code_inj (by omega) lo (by omega) red hu sec'.1 (by dsimp [digitAt]; omega)
    (valBound car nx) (valBound car' mx) cod cod'
  subst U; subst V
  obtain ⟨en,eb⟩ := oriented_carry_injective (by omega) (by omega) car car'
  congr 1 <;> omega

private theorem relation_packing {α β : Type} [Inhabited β] (xs : List α) (ys : List β)
    (nodup : xs.Nodup) (W : α → β → Prop) (cover : ∀ x ∈ xs, ∃ y ∈ ys, W x y)
    (unique : ∀ x ∈ xs, ∀ x' ∈ xs, ∀ y, W x y → W x' y → x=x') : xs.length≤ys.length := by
  classical
  let f (x : α) := if h : x∈xs then Classical.choose (cover x h) else default
  have fp (x : α) (h : x∈xs) : f x∈ys ∧ W x (f x) := by
    simpa only [f,dif_pos h] using Classical.choose_spec (cover x h)
  have nd : (xs.map f).Nodup := List.pairwise_map.mpr (nodup.imp_of_mem (fun hx hx' ne eq =>
    ne (unique _ hx _ hx' _ ((fp _ hx).2) (eq.symm ▸ (fp _ hx').2))))
  have sub : xs.map f ⊆ ys := by
    intro y hy; obtain ⟨x,hx,eq⟩ := List.mem_map.mp hy; exact eq ▸ (fp x hx).1
  simpa using nd.length_le_of_subset sub

/-- Uniform, finite version of the geometric comparison of section 17.3.
At X=d*T² the only logarithm is in d, not in the auxiliary scale T. -/
theorem root_count_comparison {d k T : Nat} (hk : 1≤k) (lo : (k : Int)^2<d)
    (hi : (d : Int)<((k : Int)+1)^2) (ht : 1≤T) :
    (rootTable d (d*T^2)).length≤128*reducedCount d*(k.log2+3)*k*T^2 := by
  have cover (x : Nat × Nat) : x∈rootTable d (d*T^2) → ∃ s ∈ rootSlots d k T, Fits d k T x s := by
    cases x; exact root_has_slot hk lo hi ht
  have unique (x : Nat × Nat) (hx : x∈rootTable d (d*T^2)) (x' : Nat × Nat)
      (hx' : x'∈rootTable d (d*T^2)) (y : RootSlot) : Fits d k T x y → Fits d k T x' y → x=x' := by
    cases x; cases x'; exact slot_unique hk lo ht hx hx'
  have h := relation_packing _ _ (rootTable_nodup _ _) _ cover unique
  have size : (rootSlots d k T).length=128*reducedCount d*(k.log2+3)*k*T^2 := by
    simp [rootSlots,cart_len,reducedCount]
    grind
  rwa [size] at h

#print axioms modulus_to_reduced_sector
#print axioms oriented_carry_injective
#print axioms root_count_comparison

/-- The arithmetic density input required at the square sampling scales.
One scale per discriminant and exponent suffices. -/
def RootDensityAt (m : Nat) : Prop := ∃ D : Nat, ∀ d : Nat, D≤d →
    SquarefreeNat d → (d%4=2 ∨ d%4=3) → ∃ T : Nat, 1≤T ∧
      (d*T^2)^m≤d*((rootTable d (d*T^2)).length)^m

def RootDensityLower : Prop := ∀ m : Nat, 1≤m → RootDensityAt m

private theorem quadratic_below_power (j : Nat) (hj : 6≤j) : (j+1)^2≤2^j := by
  induction j with
  | zero => omega
  | succ n ih =>
    by_cases base : n=5
    · subst n; decide
    have h := ih (by omega)
    have a := Nat.mul_le_mul (show 6≤n by omega) (show 6≤n by omega)
    rw [Nat.pow_succ]
    grind

private theorem absorb_log_factor (m : Nat) (hm : 1≤m) :
    ∃ K : Nat, ∀ k : Nat, K≤k → (128*(k.log2+3))^m≤k := by
  let b := 1024*(m+1)
  refine ⟨2^(b*m),fun k hk => ?_⟩
  have kp : 0<k := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hk
  have bl := (Nat.le_log2 (by omega : k≠0)).mpr hk
  let j := k.log2/m
  have bj : b≤j := (Nat.le_div_iff_mul_le hm).mpr bl
  have upper := Nat.lt_mul_div_succ k.log2 hm
  change k.log2<m*(j+1) at upper
  have size := quadratic_below_power j (by dsimp [b] at bj; omega)
  have coeff : 128*(m+3)≤j+1 := by dsimp [b] at bj; omega
  have l := Nat.mul_le_mul_right (j+1) coeff
  have x : 128*(k.log2+3)≤(j+1)^2 := by grind
  have exp := Nat.div_mul_le_self k.log2 m
  change j*m≤k.log2 at exp
  calc (128*(k.log2+3))^m ≤ (2^j)^m := Nat.pow_le_pow_left (Nat.le_trans x size) _
       _ = 2^(j*m) := (Nat.pow_mul ..).symm
       _ ≤ 2^k.log2 := Nat.pow_le_pow_right (by decide) exp
       _ ≤ k := Nat.log2_self_le (by omega)

private theorem lower_at_of_root_density (h : Nat) (hh : 2≤h) (density : RootDensityAt (4*h)) : LowerAt h := by
  let m := 4*h
  have mp : 1≤m := by dsimp [m]; omega
  obtain ⟨K,absorb⟩ := absorb_log_factor m mp
  obtain ⟨E,H⟩ := density
  refine ⟨max E ((K+2)^2),fun d hd hf hard => ?_⟩
  let k := d.sqrt
  have kl : k^2≤d := by simpa [k,Nat.pow_two] using Nat.sqrt_le d
  have hi : d<(k+1)^2 := by simpa [k,Nat.pow_two] using Nat.lt_succ_sqrt d
  have low : k^2<d := by
    have s := sq_mod_four (k : Int)
    have cast : ((k^2:Nat):Int)=(k:Int)^2 := by simp
    omega
  have big : K+1≤k := by
    by_cases e : K+1≤k
    · exact e
    · have := Nat.pow_le_pow_left (show k+1≤K+2 by omega) 2
      omega
  obtain ⟨T,ht,rho⟩ := H d (by omega) hf hard
  have s := root_count_comparison (by omega : 1≤k)
    (by simpa using Int.ofNat_lt.mpr low) (by simpa using Int.ofNat_lt.mpr hi) ht
  let C := 128*(k.log2+3)
  let R := reducedCount d
  have comp : (rootTable d (d*T^2)).length≤(C*k*R)*T^2 := by dsimp [C,R]; grind
  have bigPow := Nat.mul_le_mul_left d (Nat.pow_le_pow_left comp m)
  have canceled : d^m≤d*((C*k*R)^m) := by
    apply Nat.le_of_mul_le_mul_right (c := (T^2)^m) _ (Nat.pow_pos (Nat.pow_pos (by omega)))
    rw [←Nat.mul_pow]
    calc (d*T^2)^m ≤ d*((rootTable d (d*T^2)).length)^m := rho
         _ ≤ d*((C*k*R)*T^2)^m := bigPow
         _ = _ := by rw [Nat.mul_pow]; grind
  have csmall : C^m≤k := absorb k (by omega)
  have dp : 0<d := by omega
  have kd : k<d := by
    have := Nat.mul_le_mul_left k (show 1≤k by omega)
    grind
  by_cases good : d^(h-1)<R^(2*h)
  · exact good
  have bad : R^m≤d^(2*(h-1)) := by
    calc R^m = (R^(2*h))^2 := by rw [←Nat.pow_mul]; congr 1; dsimp [m]; omega
         _ ≤ (d^(h-1))^2 := Nat.pow_le_pow_left (by omega) _
         _ = _ := by rw [←Nat.pow_mul,Nat.mul_comm (h-1) 2]
  have ksmall : k^m≤d^(2*h) := by
    rw [show m=2*(2*h) by dsimp [m]; omega,Nat.pow_mul]
    exact Nat.pow_le_pow_left kl _
  have contradiction : d*((C*k*R)^m)<d^m := by
    calc d*((C*k*R)^m) = d*(C^m*(k^m*R^m)) := by simp only [Nat.mul_pow,Nat.mul_assoc]
         _ ≤ d*(k*(d^(2*h)*d^(2*(h-1)))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul csmall (Nat.mul_le_mul ksmall bad))
         _ < d*(d*(d^(2*h)*d^(2*(h-1)))) := by
            apply Nat.mul_lt_mul_of_pos_left _ dp
            exact Nat.mul_lt_mul_of_pos_right kd (Nat.mul_pos (Nat.pow_pos dp) (Nat.pow_pos dp))
         _ = d^m := by
            rw [←Nat.pow_add,←Nat.pow_succ',←Nat.pow_succ']
            congr 1
            dsimp [m]; omega
  omega

theorem reduced_lower_of_root_density (density : RootDensityLower) : ReducedSizeLower :=
  fun h hh => lower_at_of_root_density h hh (density (4*h) (by omega))

#print axioms reduced_lower_of_root_density


private theorem square_gap_window {x r H : Int} (hx : 0≤x) (hr : 0<r) (hh : 0≤H)
    (lo : -(H*r)≤x^2-r^2) (hi : x^2-r^2≤H*r) : -H≤x-r ∧ x-r≤H := by
  constructor
  · by_cases l : -H≤x-r
    · exact l
    · have z := Int.mul_lt_mul_of_pos_right (show H<r-x by omega) hr
      have t := Int.mul_nonneg hx (show 0≤r-x by omega)
      grind
  · by_cases l : x-r≤H
    · exact l
    · have z := Int.mul_lt_mul_of_pos_right (show H<x-r by omega) hr
      have t := Int.mul_nonneg hx (show 0≤x-r by omega)
      grind

/-- Two near-isotropic primitive-column candidates with comparable positive
denominators, on the same side of the midpoint of the two roots. -/
theorem shell_column_det_bound {d k A P Q x y X Y : Int} (hk : 1≤k) (lo : k^2<d)
    (red : CFReduced d A P Q) (yp : 0<y) (Yp : 0<Y) (l : y<2*Y) (r : Y<2*y)
    (f : -3*k≤formValue A P Q x y ∧ formValue A P Q x y≤3*k)
    (g : -3*k≤formValue A P Q X Y ∧ formValue A P Q X Y≤3*k)
    (side : (0≤A*x-P*y) ↔ (0≤A*X-P*Y)) :
    -16≤x*Y-X*y ∧ x*Y-X*y≤16 := by
  have ha := red.2.1
  have he := red.1
  let D := d*(y*Y)^2
  have dpos : 0<d := by have := sq_nonneg' k; omega
  have prod := Int.mul_pos yp Yp
  have nn := Int.mul_pos dpos (Int.pow_pos (m := 2) prod)
  obtain ⟨m,hm,ml,mh⟩ := isqrt_bounds D (by dsimp [D]; omega)
  have kprod := Int.mul_pos (show 0<k by omega) prod
  have mlow : k*y*Y≤m := by
    by_cases h : k*y*Y≤m
    · exact h
    · have sq := square_le (a := m+1) (k := k*y*Y) (by grind) (by omega)
      have t := Int.mul_lt_mul_of_pos_right lo (Int.pow_pos (m := 2) prod)
      dsimp [D] at mh; grind
  have err : 0≤D-m^2 ∧ D-m^2≤2*m := by grind
  have mp : 0<m := by grind
  have approx (a b c s : Int) (bpos : 0<b) (cpos : 0<c) (gap : c<2*b)
      (eq : b*c=y*Y) (value : -3*k≤formValue A P Q a b ∧ formValue A P Q a b≤3*k)
      (sg : s^2=1) (pos : 0≤s*(A*a-P*b)) : -8*A≤s*(A*a-P*b)*c-m ∧ s*(A*a-P*b)*c-m≤8*A := by
    let W := s*(A*a-P*b)*c
    have wp := Int.mul_nonneg pos (show 0≤c by omega)
    have id : W^2-D=A*c^2*formValue A P Q a b := by
      dsimp [D,W]
      rw [←eq,←he,Int.mul_pow,Int.mul_pow,sg]
      dsimp [formValue]; grind
    have scale := Int.mul_pos ha (Int.pow_pos (m := 2) cpos)
    have lb := Int.mul_le_mul_of_nonneg_left value.1 (show 0≤A*c^2 by omega)
    have ub := Int.mul_le_mul_of_nonneg_left value.2 (show 0≤A*c^2 by omega)
    have cp := Int.mul_le_mul_of_nonneg_right (show c≤2*b by omega) (show 0≤c by omega)
    have kA := Int.mul_pos (show 0<k by omega) ha
    have z := Int.mul_le_mul_of_nonneg_left cp (show 0≤3*(k*A) by omega)
    have m₁ : k*(b*c)≤m := by rw [eq]; grind
    have z' := Int.mul_le_mul_of_nonneg_left m₁ (show 0≤6*A by omega)
    have ma := Int.mul_nonneg (show 0≤A-1 by omega) hm
    rw [show -8*A= -(8*A) by grind]
    apply square_gap_window (x := W) wp mp (by omega : 0≤8*A)
    · grind only
    · grind only
  have a : -16*A≤A*(x*Y-X*y) ∧ A*(x*Y-X*y)≤16*A := by
    by_cases plus : 0≤A*x-P*y
    · have h := approx x y Y 1 yp Yp r rfl f (by decide) (by grind)
      have h' := approx X Y y 1 Yp yp l (Int.mul_comm _ _) g (by decide) (by have := side.mp plus; grind)
      grind only
    · have h := approx x y Y (-1) yp Yp r rfl f (by decide) (by grind)
      have h' := approx X Y y (-1) Yp yp l (Int.mul_comm _ _) g (by decide) (by have h := side.mpr; grind)
      grind only
  exact ⟨(Int.mul_le_mul_left ha).mp (by grind),(Int.mul_le_mul_left ha).mp (by grind)⟩

/-- In one dyadic row interval a determinant against a fixed primitive
column determines the entire column. -/
theorem primitive_shell_column_unique {x y X Y U V S i j : Int}
    (bez : i*x+j*y=1) (base : S≤y) (yp : 0<y)
    (l : S≤Y ∧ Y<2*S) (r : S≤V ∧ V<2*S) (eq : x*Y-X*y=x*V-U*y) :
    X=U ∧ Y=V := by
  have mul : (Y-V)=y*(i*(X-U)+j*(Y-V)) := by
    calc Y-V = (i*x+j*y)*(Y-V) := by rw [bez]; grind
         _ = _ := by have := congrArg (fun a : Int => i*a) eq; grind
  have ev : Y=V := by
    let z := i*(X-U)+j*(Y-V)
    change Y-V=y*z at mul
    by_cases pos : 1≤z
    · have := Int.mul_le_mul_of_nonneg_left pos (show 0≤y by omega); grind
    by_cases neg : z≤ -1
    · have := Int.mul_le_mul_of_nonneg_left neg (show 0≤y by omega); grind
    · have : z=0 := by omega
      rw [this] at mul; omega
  subst V
  exact ⟨Int.eq_of_mul_eq_mul_left (by omega : y≠0) (by grind),rfl⟩

private def ColumnCondition (k A P Q : Int) (H : Nat) (w : Int × Int) : Prop :=
  PrimitiveColumn w.1 w.2 ∧ 0<w.2 ∧ w.2≤(H:Int) ∧ -3*k≤formValue A P Q w.1 w.2 ∧ formValue A P Q w.1 w.2≤3*k

theorem positive_column_count {d k A P Q : Int} {H : Nat} (hk : 1≤k) (lo : k^2<d)
    (red : CFReduced d A P Q) (xs : List (Int × Int)) (nd : xs.Nodup)
    (ok : ∀ w ∈ xs, ColumnCondition k A P Q H w) :
    xs.length≤66*(H.log2+1) := by
  classical
  let bin (w : Int × Int) := w.2.toNat.log2
  let side (w : Int × Int) := decide (0≤A*w.1-P*w.2)
  let Has (b : Nat) (s : Bool) := ∃ w ∈ xs, bin w=b ∧ side w=s
  let anchor (b : Nat) (s : Bool) : Int × Int :=
    if e : Has b s then Classical.choose e else (0,0)
  have witness (w : Int × Int) (m : w∈xs) :
      anchor (bin w) (side w) ∈ xs ∧ bin (anchor (bin w) (side w))=bin w ∧ side (anchor (bin w) (side w))=side w := by
    have ex : Has (bin w) (side w) := ⟨w,m,rfl,rfl⟩
    simpa only [anchor,dif_pos ex] using Classical.choose_spec ex
  have bounds (w : Int × Int) (h : w∈xs) :
      0<(2:Int)^(bin w) ∧ (2:Int)^(bin w)≤w.2 ∧ w.2<2*(2:Int)^(bin w) ∧ bin w≤H.log2 := by
    obtain ⟨_,wp,wH,_⟩ := ok w h
    have l := Nat.log2_self_le (by omega : w.2.toNat≠0)
    have r := Nat.lt_log2_self (n := w.2.toNat)
    have m := (Nat.le_log2 (by omega : H≠0)).mpr (show 2^(bin w)≤H by dsimp [bin]; omega)
    have e := Int.ofNat_le.mpr l
    have e' := Int.ofNat_lt.mpr r
    simp only [Int.natCast_pow,Int.cast_ofNat_Int,Int.toNat_of_nonneg (show 0≤w.2 by omega),Int.pow_succ] at e e'
    exact ⟨Int.pow_pos (by decide),e,by dsimp [bin]; grind,m⟩
  let det (t w : Int × Int) := t.1*w.2-w.1*t.2
  let S (w : Int × Int) := anchor (bin w) (side w)
  have band (w : Int × Int) (h : w∈xs) : -16≤det (S w) w ∧ det (S w) w≤16 := by
    obtain ⟨hm,hb,hs⟩ := witness w h
    change S w ∈ xs at hm
    change bin (S w)=bin w at hb
    have b := bounds (S w) hm
    rw [hb] at b
    have b' := bounds w h
    have l := ok (S w) hm
    have r := ok w h
    exact shell_column_det_bound hk lo red l.2.1 r.2.1 (by omega) (by omega) l.2.2.2 r.2.2.2
      (by simpa [side,S] using hs)
  let slots := cartRows (List.range (H.log2+1)) (cartRows [false,true] (List.range 33))
  let f (w : Int × Int) := (bin w,side w,(det (S w) w+16).toNat)
  have pre (w : Int × Int) (h : w∈xs) : f w ∈ slots := by
    dsimp only [f,slots]
    rw [cart_mem,cart_mem]
    have b := bounds w h
    have e := band w h
    exact ⟨List.mem_range.mpr (by omega),by cases side w <;> simp,List.mem_range.mpr (by omega)⟩
  have inj (w : Int × Int) (h : w∈xs) (w' : Int × Int) (h' : w'∈xs) (eq : f w=f w') : w=w' := by
    have eb := congrArg Prod.fst eq
    have es := congrArg (fun a => a.2.1) eq
    have ed := congrArg (fun a => a.2.2) eq
    change bin w=bin w' at eb
    change side w=side w' at es
    have ea : S w=S w' := by dsimp [S]; rw [eb,es]
    change (det (S w) w+16).toNat=(det (S w') w'+16).toNat at ed
    have l := band w h
    have r := band w' h'
    rw [←ea] at r ed
    have de : det (S w) w=det (S w) w' := by omega
    obtain ⟨hm,hb,hs⟩ := witness w h
    change S w∈xs at hm
    change bin (S w)=bin w at hb
    obtain ⟨⟨i,j,bez⟩,pos,_⟩ := ok (S w) hm
    have a := bounds (S w) hm
    rw [hb] at a
    have b := bounds w h
    have c := bounds w' h'
    rw [←eb] at c
    obtain ⟨e₁,e₂⟩ := primitive_shell_column_unique bez a.2.1 pos ⟨b.2.1,b.2.2.1⟩ ⟨c.2.1,c.2.2.1⟩ de
    exact Prod.ext e₁ e₂
  have card := relation_packing xs slots nd (fun w s => f w=s)
    (fun w h => ⟨f w,pre w h,rfl⟩) (fun w h v g _ a b => inj w h v g (a.trans b.symm))
  change xs.length≤_ at card
  dsimp only [slots] at card
  simp only [cart_len,List.length_range,List.length_cons,List.length_nil] at card
  omega

#print axioms shell_column_det_bound
#print axioms positive_column_count

private def poly2 (a b c x y : Int) := a*x^2+b*x*y+c*y^2
private def resultant (A B C a b c : Int) := (A*c-a*C)^2-(A*b-a*B)*(B*c-b*C)

set_option maxHeartbeats 1600000 in
private theorem resultant_axis_bound {A B C a b c x y : Int} {K H : Nat}
    (nz : resultant A B C a b c≠0)
    (hA : A.natAbs≤K) (hB : B.natAbs≤K) (hC : C.natAbs≤K)
    (ha : a.natAbs≤K) (hb : b.natAbs≤K) (hc : c.natAbs≤K)
    (hx : x.natAbs≤H) (hy : y.natAbs≤H)
    (f : (poly2 A B C x y).natAbs≤K) (g : (poly2 a b c x y).natAbs≤K) :
    y.natAbs^3≤12*K^4*H := by
  let r := A*b-a*B
  let s := A*c-a*C
  have minor {p q u v : Int} (p' : p.natAbs≤K) (q' : q.natAbs≤K)
      (u' : u.natAbs≤K) (v' : v.natAbs≤K) : (p*q-u*v).natAbs≤2*K^2 := by
    have l := Int.natAbs_sub_le (p*q) (u*v)
    simp only [Int.natAbs_mul] at l
    have := Nat.mul_le_mul p' q'; have := Nat.mul_le_mul u' v'
    grind
  have r' := minor hA hb ha hB
  have s' := minor hA hc ha hC
  let K3 := K*(2*K^2)
  have lin {p q u : Int} (p' : p.natAbs≤K) (q' : q.natAbs≤K) (u' : u.natAbs≤K) :
      (p*r*x+(q*r-u*s)*y).natAbs≤3*K3*H := by
    have hsub := Int.natAbs_sub_le (q*r) (u*s)
    simp only [Int.natAbs_mul] at hsub
    have pr := Nat.mul_le_mul p' r'
    have qr := Nat.mul_le_mul q' r'
    have us := Nat.mul_le_mul u' s'
    change p.natAbs*r.natAbs≤K3 at pr
    change q.natAbs*r.natAbs≤K3 at qr
    change u.natAbs*s.natAbs≤K3 at us
    have h1 := Nat.mul_le_mul pr hx
    have h2 := Nat.mul_le_mul (show (q*r-u*s).natAbs≤2*K3 by omega) hy
    have h := Int.natAbs_add_le (p*r*x) ((q*r-u*s)*y)
    simp only [Int.natAbs_mul] at h
    grind
  let L := a*r*x+(b*r-a*s)*y
  let M := A*r*x+(B*r-A*s)*y
  have id : resultant A B C a b c*y^3=L*poly2 A B C x y-M*poly2 a b c x y := by
    dsimp [resultant,L,M,r,s,poly2]; grind
  have le := Int.natAbs_sub_le (L*poly2 A B C x y) (M*poly2 a b c x y)
  rw [←id] at le
  simp only [Int.natAbs_mul,Int.natAbs_pow] at le
  have lf := Nat.mul_le_mul (lin ha hb ha) f
  have mg := Nat.mul_le_mul (lin hA hB hA) g
  have nr : 1≤(resultant A B C a b c).natAbs := by omega
  have scale := Nat.mul_le_mul_right (y.natAbs^3) nr
  change L.natAbs*(poly2 A B C x y).natAbs≤3*K3*H*K at lf
  change M.natAbs*(poly2 a b c x y).natAbs≤3*K3*H*K at mg
  dsimp [K3] at lf mg
  grind only

theorem pair_column_height {d A P Q a p q x y : Int} {K : Nat}
    (f : P^2+A*Q=d) (g : p^2+a*q=d) (distinct : (pairTrace A P Q a p q)^2≠4*d^2)
    (hA : A.natAbs≤K) (hP : (2*P).natAbs≤K) (hQ : Q.natAbs≤K)
    (ha : a.natAbs≤K) (hp : (2*p).natAbs≤K) (hq : q.natAbs≤K)
    (l : (formValue A P Q x y).natAbs≤K) (r : (formValue a p q x y).natAbs≤K) :
    max x.natAbs y.natAbs≤12*K^4 := by
  let H := max x.natAbs y.natAbs
  have hx : x.natAbs≤H := Nat.le_max_left ..; have hy : y.natAbs≤H := Nat.le_max_right ..
  have id : resultant A (-(2*P)) (-Q) a (-(2*p)) (-q)=(pairTrace A P Q a p q)^2-4*d^2 := by
    have e := pair_commutator_det f g
    dsimp [resultant]; grind only
  have nz : resultant A (-(2*P)) (-Q) a (-(2*p)) (-q)≠0 := by omega
  have fwd : poly2 A (-(2*P)) (-Q) x y=formValue A P Q x y := by dsimp [poly2,formValue]; grind
  have bwd : poly2 a (-(2*p)) (-q) x y=formValue a p q x y := by dsimp [poly2,formValue]; grind
  have yy := resultant_axis_bound nz hA (by simpa using hP) (by simpa using hQ) ha
    (by simpa using hp) (by simpa using hq) hx hy (fwd ▸ l) (bwd ▸ r)
  have swap : resultant (-Q) (-(2*P)) A (-q) (-(2*p)) a=resultant A (-(2*P)) (-Q) a (-(2*p)) (-q) := by dsimp [resultant]; grind
  have xx := resultant_axis_bound (swap ▸ nz) (by simpa using hQ) (by simpa using hP) hA
    (by simpa using hq) (by simpa using hp) ha hy hx
    (by rwa [show poly2 (-Q) (-(2*P)) A y x=formValue A P Q x y by dsimp [poly2,formValue]; grind])
    (by rwa [show poly2 (-q) (-(2*p)) a y x=formValue a p q x y by dsimp [poly2,formValue]; grind])
  have cube : H^3≤12*K^4*H := by dsimp [H] at *; cases Nat.le_total x.natAbs y.natAbs with
                                  | inl h => simpa [Nat.max_eq_right h] using yy
                                  | inr h => simpa [Nat.max_eq_left h] using xx
  by_cases zero : H=0
  · change H≤_; omega
  · have h2 : H^2≤12*K^4 := Nat.le_of_mul_le_mul_right (by simpa only [←Nat.pow_succ] using cube) (by omega : 0<H)
    have := Nat.mul_le_mul_left H (show 1≤H by omega)
    change H≤_; grind

#print axioms pair_column_height
private def flipColumn (w : Int × Int) : Int × Int := (-w.1,-w.2)

private theorem flip_primitive {x y : Int} (p : PrimitiveColumn x y) : PrimitiveColumn (-x) (-y) := by
  obtain ⟨i,j,e⟩ := p
  exact ⟨-i,-j,by grind⟩

private theorem signed_column_count {d k A P Q : Int} {H : Nat} (hk : 1≤k) (lo : k^2<d)
    (red : CFReduced d A P Q) (xs : List (Int × Int)) (nd : xs.Nodup)
    (ok : ∀ w ∈ xs, PrimitiveColumn w.1 w.2 ∧ w.2.natAbs≤H ∧
      -3*k≤formValue A P Q w.1 w.2 ∧ formValue A P Q w.1 w.2≤3*k) :
    xs.length≤134*(H.log2+1) := by
  let pos := xs.filter fun w => decide (0<w.2)
  let neg := xs.filter fun w => decide (w.2<0)
  have ppos : pos.length≤66*(H.log2+1) := by
    apply positive_column_count hk lo red pos (List.Pairwise.filter _ nd)
    intro w hw
    obtain ⟨m,h⟩ := List.mem_filter.mp hw
    obtain ⟨p,size,f,g⟩ := ok _ m
    have h' : 0<w.2 := of_decide_eq_true h
    exact ⟨p,h',by omega,f,g⟩
  have dn : (neg.map flipColumn).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.Pairwise.filter _ nd).imp fun h eq => h (by
      have e₁ := congrArg Prod.fst eq
      have e₂ := congrArg Prod.snd eq
      exact Prod.ext (by simpa [flipColumn] using e₁) (by simpa [flipColumn] using e₂))
  have nneg : neg.length≤66*(H.log2+1) := by
    have h := positive_column_count (H := H) hk lo red _ dn (by
      intro w mem
      obtain ⟨u,m,rfl⟩ := List.mem_map.mp mem
      obtain ⟨m,l⟩ := List.mem_filter.mp m
      obtain ⟨p,size,f,g⟩ := ok u m
      have h' : u.2<0 := of_decide_eq_true l
      have e : formValue A P Q (-u.1) (-u.2)=formValue A P Q u.1 u.2 := by dsimp [formValue]; grind
      exact ⟨flip_primitive p,by dsimp [flipColumn]; omega,by dsimp [flipColumn]; omega,e ▸ f,e ▸ g⟩)
    simpa using h
  let ys := pos++neg++[(1,0),(-1,0)]
  have sub : xs ⊆ ys := by
    intro w mem
    rcases w with ⟨x,y⟩
    by_cases p : 0<y
    · simp [ys,pos,List.mem_filter,mem,p]
    by_cases n : y<0
    · simp [ys,neg,List.mem_filter,mem,n]
    have z : y=0 := by omega
    subst y
    obtain ⟨⟨i,j,e⟩,_,_,_⟩ := ok _ mem
    change i*x+j*0=1 at e
    have dvd : x ∣ (1:Int) := ⟨i,by grind⟩
    have h := Int.natAbs_dvd_natAbs.mpr dvd
    have a := Nat.eq_one_of_dvd_one h
    have sign : x=1 ∨ x= -1 := by omega
    rcases sign with rfl|rfl <;> simp [ys]
  have le := nd.length_le_of_subset sub
  simp only [ys,List.length_append,List.length_cons,List.length_nil] at le
  omega

private def intInterval (H : Nat) := (List.range (2*H+1)).map fun (j : Nat) => (j:Int)-(H:Int)

private theorem intInterval_nodup (H : Nat) : (intInterval H).Nodup :=
  List.pairwise_map.mpr ((List.nodup_range (n := 2*H+1)).imp fun h e => h (by omega))

private theorem mem_intInterval {x : Int} {H : Nat} (h : x.natAbs≤H) : x ∈ intInterval H := by
  apply List.mem_map.mpr
  exact ⟨(x+(H:Int)).toNat,List.mem_range.mpr (by omega),by omega⟩

private theorem cart_nodup {a : List α} {b : List β} (l : a.Nodup) (r : b.Nodup) :
    (cartRows a b).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro _ _
    exact List.pairwise_map.mpr (r.imp fun h e => h (congrArg Prod.snd e))
  · apply l.imp
    intro x y ne u hu v hv eq
    obtain ⟨i,_,iu⟩ := List.mem_map.mp hu
    obtain ⟨j,_,jv⟩ := List.mem_map.mp hv
    exact ne (congrArg Prod.fst (iu.trans (eq.trans jv.symm)))

private theorem reduced_coefficient_bound {d k A P Q : Int} (hk : 1≤k) (hi : d<(k+1)^2)
    (red : CFReduced d A P Q) : A.natAbs≤(3*k).toNat ∧ (2*P).natAbs≤(3*k).toNat ∧ Q.natAbs≤(3*k).toNat := by
  obtain ⟨e,ha,hq,l,r⟩ := red
  have pos := Int.mul_pos ha hq
  have pk : P≤k := by
    by_cases h : P≤k
    · exact h
    · have := square_le (a := k+1) (k := P) (by omega) (by omega); omega
  have sum : A+Q<2*(k+1) := by
    by_cases h : A+Q<2*(k+1)
    · exact h
    · have := square_le (a := 2*(k+1)) (k := A+Q) (by omega) (by omega)
      have := Int.mul_pos (show 0<2*P-(A-Q) by omega) (show 0<2*P+(A-Q) by omega)
      grind
  omega

def CommonColumn (K : Nat) (A P Q a p q : Int) (w : Int × Int) : Prop :=
  PrimitiveColumn w.1 w.2 ∧ (formValue A P Q w.1 w.2).natAbs≤K ∧ (formValue a p q w.1 w.2).natAbs≤K

/-- The multiplicity bound for all changes of basis inside a fixed
simultaneous integral class. Independence of the two forms bounds the
column heights first, so the logarithm only depends on the discriminant. -/
theorem common_basis_count {d k A P Q a p q : Int} (hk : 1≤k) (lo : k^2<d) (hi : d<(k+1)^2)
    (f : CFReduced d A P Q) (g : CFReduced d a p q) (nz : (pairTrace A P Q a p q)^2≠4*d^2)
    (bs : List ((Int × Int) × (Int × Int))) (nd : bs.Nodup)
    (bound : ∀ b ∈ bs, CommonColumn (3*k).toNat A P Q a p q b.1 ∧ CommonColumn (3*k).toNat A P Q a p q b.2) :
    bs.length≤(134*((12*(3*k).toNat^4).log2+1))^2 := by
  classical
  let K := (3*k).toNat
  let H := 12*K^4
  let cols := (cartRows (intInterval H) (intInterval H)).filter fun w =>
    decide (PrimitiveColumn w.1 w.2 ∧ (formValue A P Q w.1 w.2).natAbs≤K)
  have cf := reduced_coefficient_bound hk hi f
  have cg := reduced_coefficient_bound hk hi g
  have contains {w : Int × Int} (c : CommonColumn K A P Q a p q w) : w∈cols := by
    obtain ⟨pr,b,b'⟩ := c
    have ht := pair_column_height f.1 g.1 nz cf.1 cf.2.1 cf.2.2 cg.1 cg.2.1 cg.2.2 b b'
    exact List.mem_filter.mpr ⟨cart_mem.mpr ⟨mem_intInterval (Nat.le_trans (Nat.le_max_left ..) ht),
      mem_intInterval (Nat.le_trans (Nat.le_max_right ..) ht)⟩,decide_eq_true ⟨pr,b⟩⟩
  have size : cols.length≤134*(H.log2+1) := by
    apply signed_column_count hk lo f _ (List.Pairwise.filter _ (cart_nodup (intInterval_nodup H) (intInterval_nodup H)))
    intro w hw
    obtain ⟨box,prop⟩ := List.mem_filter.mp hw
    have b := (cart_mem.mp box).2
    obtain ⟨j,mem,e⟩ := List.mem_map.mp b
    have jb := List.mem_range.mp mem
    obtain ⟨pr,sz⟩ := of_decide_eq_true prop
    have e' : (j:Int)-H=w.2 := e
    dsimp [K] at sz
    exact ⟨pr,by omega,by omega,by omega⟩
  have sub : bs ⊆ cartRows cols cols := fun b m => cart_mem.mpr ⟨contains (bound b m).1,contains (bound b m).2⟩
  have result := nd.length_le_of_subset sub
  rw [cart_len] at result
  exact Nat.le_trans result (by simpa [Nat.pow_two] using Nat.mul_le_mul size size)

#print axioms common_basis_count
abbrev FormTriple := Int × Int × Int
abbrev IntegralBasisPair := (Int × Int) × (Int × Int)

def basisDet (w : IntegralBasisPair) := w.1.1*w.2.2-w.1.2*w.2.1

/-- Coefficient action corresponding to conjugation of the traceless
matrix. Multiplying the quadratic form by det(w) accounts for orientation. -/
def changedForm (A P Q : Int) (w : IntegralBasisPair) : FormTriple :=
  let e := basisDet w
  (e*formValue A P Q w.1.1 w.1.2,
   -(e*formPolar A P Q w.1.1 w.1.2 w.2.1 w.2.2),
   -(e*formValue A P Q w.2.1 w.2.2))

private theorem changed_columns {d k A P Q : Int} {w : IntegralBasisPair}
    (hk : 1≤k) (hi : d<(k+1)^2) (unit : basisDet w=1 ∨ basisDet w= -1)
    (red : CFReduced d (changedForm A P Q w).1 (changedForm A P Q w).2.1 (changedForm A P Q w).2.2) :
    (formValue A P Q w.1.1 w.1.2).natAbs≤(3*k).toNat ∧
    (formValue A P Q w.2.1 w.2.2).natAbs≤(3*k).toNat := by
  have ⟨l,_,r⟩ := reduced_coefficient_bound hk hi red
  rcases unit with e|e <;> simpa [changedForm,e] using And.intro l r

private theorem basis_primitive {w : IntegralBasisPair} (unit : basisDet w=1 ∨ basisDet w= -1) :
    PrimitiveColumn w.1.1 w.1.2 ∧ PrimitiveColumn w.2.1 w.2.2 := by
  rcases w with ⟨⟨x,y⟩,X,Y⟩
  change x*Y-y*X=1 ∨ x*Y-y*X= -1 at unit
  rcases unit with e|e
  · exact ⟨⟨Y,-X,by grind⟩,⟨-y,x,by grind⟩⟩
  · exact ⟨⟨-Y,X,by grind⟩,⟨y,-x,by grind⟩⟩

/-- Number of distinct reduced pairs in a simultaneous GL₂(ℤ)-orbit. -/
theorem reduced_orbit_multiplicity {d k A P Q a p q : Int} (hk : 1≤k) (lo : k^2<d) (hi : d<(k+1)^2)
    (f : CFReduced d A P Q) (g : CFReduced d a p q) (nz : (pairTrace A P Q a p q)^2≠4*d^2)
    (xs : List (FormTriple × FormTriple)) (nd : xs.Nodup)
    (red : ∀ t ∈ xs, CFReduced d t.1.1 t.1.2.1 t.1.2.2 ∧ CFReduced d t.2.1 t.2.2.1 t.2.2.2)
    (orbit : ∀ t ∈ xs, ∃ w : IntegralBasisPair, (basisDet w=1 ∨ basisDet w= -1) ∧
      t=(changedForm A P Q w,changedForm a p q w)) :
    xs.length≤(134*((12*(3*k).toNat^4).log2+1))^2 := by
  classical
  let b (t : FormTriple × FormTriple) : IntegralBasisPair :=
    if h : t∈xs then Classical.choose (orbit t h) else default
  have repr (t : FormTriple × FormTriple) (h : t∈xs) :
      (basisDet (b t)=1 ∨ basisDet (b t)= -1) ∧ t=(changedForm A P Q (b t),changedForm a p q (b t)) := by
    simpa only [b,dif_pos h] using Classical.choose_spec (orbit t h)
  have inj : (xs.map b).Nodup := by
    apply List.pairwise_map.mpr
    exact nd.imp_of_mem fun hx hy ne eq => ne (by
      have x := (repr _ hx).2
      have y := (repr _ hy).2
      rw [eq] at x
      exact x.trans y.symm)
  have h := common_basis_count hk lo hi f g nz _ inj (by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    obtain ⟨unit,eq⟩ := repr t ht
    obtain ⟨l,r⟩ := red t ht
    rw [eq] at l r
    have col := basis_primitive unit
    have u := changed_columns hk hi unit l
    have v := changed_columns hk hi unit r
    exact ⟨⟨col.1,u.1,v.1⟩,⟨col.2,u.2,v.2⟩⟩)
  simpa using h

#print axioms reduced_orbit_multiplicity

private def digitSum (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => digitSum f n + f (n+1)

private theorem digitSum_le {f g : Nat → Rat} (M : Nat) (h : ∀ i, 1≤i → i≤M → f i≤g i) :
    digitSum f M≤digitSum g M := by
  induction M with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have a := ih (fun i hi hj => h i hi (by omega))
    have b := h (n+1) (by omega) (by omega)
    simp only [digitSum]; grind

private theorem digitSum_scale (c : Rat) (f : Nat → Rat) (M : Nat) :
    digitSum (fun i => c*f i) M = c*digitSum f M := by
  induction M with
  | zero => simp [digitSum]
  | succ n ih => simp only [digitSum,ih]; grind

private theorem digitSum_congr (M : Nat) {f g : Nat → Rat} (h : ∀ i, 1≤i → i≤M → f i=g i) :
    digitSum f M=digitSum g M := Rat.le_antisymm (digitSum_le _ fun i a b => by rw [h i a b]; exact Rat.le_refl)
      (digitSum_le _ fun i a b => by rw [h i a b]; exact Rat.le_refl)

private theorem digitSum_skip (f : Nat → Rat) (M : Nat) (hm : 0<M) :
    digitSum (fun i => if i=1 then 0 else f i) M + f 1=digitSum f M := by
  induction M with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [digitSum] <;> grind
    | succ n =>
      have a := ih (by omega)
      simp only [digitSum] at a ⊢
      simp only [show n+1+1≠1 by omega,if_false]
      grind

private def cylinderLength (q r : Rat) := 1/(q*(q+r))

private theorem rat_digit_positive (i : Nat) (hi : 1≤i) : (0:Rat)<(i:Rat) := by
  exact (Rat.natCast_lt_natCast (a := 0)).mpr (by omega)

private theorem digit_length_telescope (q a : Rat) (hq : 0<q) (ha : 0<a) :
    cylinderLength a q + 1/(q*(a+q)) = 1/(q*a) := by
  have pos : 0<a+q := by grind
  have pa := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt (Rat.mul_pos ha pos))
  have pb := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt (Rat.mul_pos hq pos))
  have pc := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt (Rat.mul_pos hq ha))
  unfold cylinderLength
  have v := congrArg (fun x : Rat => x*q) pa
  have w := congrArg (fun x : Rat => x*a) pb
  have y := congrArg (fun x : Rat => x*(a+q)) pc
  have non := Rat.mul_pos (Rat.mul_pos hq ha) pos
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right (c := (q*a)*(a+q)) _ non <;> grind only

private theorem digit_length_sum {q r : Rat} (hq : 0<q) (hr : 0≤r) (M : Nat) :
    digitSum (fun i => cylinderLength ((i:Rat)*q+r) q) M ≤ cylinderLength q r := by
  have exactSum (n : Nat) : digitSum (fun i => cylinderLength ((i:Rat)*q+r) q) n+
      1/(q*(((n:Rat)+1)*q+r))=cylinderLength q r := by
    induction n with
    | zero => simp [digitSum,cylinderLength] <;> grind
    | succ n ih =>
      have nn : (0:Rat)≤(n:Rat) := (Rat.natCast_le_natCast (a := 0)).mpr (Nat.zero_le _)
      have pos := Rat.mul_pos (by grind : 0<(n:Rat)+1) hq
      have step := digit_length_telescope q (((n:Rat)+1)*q+r) hq (by grind)
      simp only [digitSum,Rat.natCast_add]
      change _ + cylinderLength (((n:Rat)+1)*q+r) q + 1/(q*(((n:Rat)+1+1)*q+r)) = _
      rw [show (((n:Rat)+1+1)*q+r)=(((n:Rat)+1)*q+r)+q by grind]
      grind only
  have nn := (Rat.natCast_le_natCast (a := 0)).mpr (Nat.zero_le M)
  have pos := Rat.mul_pos (by grind : 0<(M:Rat)+1) hq
  have p := Rat.inv_pos.mpr (Rat.mul_pos hq (by grind : 0<((M:Rat)+1)*q+r))
  have h := exactSum M
  simp only [Rat.div_def,Rat.one_mul] at h
  grind

private theorem missing_pair_loss {q r : Rat} (hq : 0<q) (hr : 0≤r) (le : r≤q) :
    cylinderLength q r ≤ 8*cylinderLength (2*q+r) (q+r) := by
  have p₀ : 0<q+r := by grind
  have p₁ : 0<2*q+r := by grind
  have p₂ : 0<(2*q+r)+(q+r) := by grind
  let a := q*(q+r)
  let b := (2*q+r)*((2*q+r)+(q+r))
  have ap : 0<a := Rat.mul_pos hq p₀
  have bp : 0<b := Rat.mul_pos p₁ p₂
  have l := Rat.mul_nonneg (by grind : 0≤q-r) (by grind : 0≤q+r)
  have h := Rat.mul_nonneg (Rat.le_of_lt hq) hr
  have small : b≤8*a := by dsimp [a,b]; grind only
  change 1/a≤8*(1/b)
  have e := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt ap)
  have e' := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt bp)
  have m := congrArg (fun t : Rat => t*b) e
  have m' := congrArg (fun t : Rat => t*a) e'
  apply Rat.le_of_mul_le_mul_right (c := a*b) _ (Rat.mul_pos ap bp)
  grind only

/-- Sum of terminal cylinder lengths after m disjoint pairs of digits
in 1..M, excluding 11 in each pair. Any globally avoiding word survives
this test. No upper bound on M is needed in the estimate. -/
def survivingMass (M : Nat) : Nat → Rat → Rat → Rat
  | 0,q,r => cylinderLength q r
  | m+1,q,r =>
    digitSum (fun i =>
      let a := (i:Rat)*q+r
      digitSum (fun j => if i=1 ∧ j=1 then 0 else survivingMass M m ((j:Rat)*a+q) a) M) M

private theorem pair_sum_bound {q r : Rat} (hq : 0<q) (hr : 0≤r) (rq : r≤q) (M : Nat) (hm : 0<M) :
    survivingMass M 1 q r ≤ (7/8:Rat)*cylinderLength q r := by
  let f (i j : Nat) := cylinderLength ((j:Rat)*((i:Rat)*q+r)+q) ((i:Rat)*q+r)
  let g (i : Nat) := digitSum (f i) M
  let out (i : Nat) := digitSum (fun j => if i=1 ∧ j=1 then 0 else f i j) M
  have rem : digitSum out M + f 1 1=digitSum g M := by
    have at1 : out 1+f 1 1=g 1 := by simpa [out,g] using digitSum_skip (f 1) M hm
    have eq : ∀ i : Nat, i≠1 → out i=g i := by intro i hi; simp [out,g,hi]
    have decomp (t : Nat → Rat) : digitSum t M=digitSum (fun i => if i=1 then 0 else t i) M+t 1 := (digitSum_skip t M hm).symm
    have same := digitSum_congr (M := M) (f := fun i => if i=1 then 0 else out i)
        (g := fun i => if i=1 then 0 else g i) (by intro i _ _; by_cases h : i=1 <;> simp [h,eq])
    rw [decomp out,decomp g,same]
    grind only
  have gbound : digitSum g M≤cylinderLength q r := Rat.le_trans (digitSum_le M (g := fun i => cylinderLength ((i:Rat)*q+r) q) (by
    intro i hi _
    have := Rat.mul_pos (rat_digit_positive i hi) hq
    exact digit_length_sum (by grind) (Rat.le_of_lt hq) M)) (digit_length_sum hq hr M)
  have f1 : f 1 1=cylinderLength (2*q+r) (q+r) := by dsimp [f]; congr 1 <;> grind
  have gap := missing_pair_loss hq hr rq
  change digitSum out M≤_
  rw [f1] at rem
  grind only

theorem surviving_mass_bound (M m : Nat) (hm : 0<M) (q r : Rat) (hq : 0<q) (hr : 0≤r) (rq : r≤q) :
    survivingMass M m q r≤(7/8:Rat)^m*cylinderLength q r := by
  induction m generalizing q r with
  | zero => simp [survivingMass]
  | succ m ih =>
    let c := (7/8:Rat)^m
    have cp : 0≤c := Rat.pow_nonneg (by grind : (0:Rat)≤7/8)
    let child (i j : Nat) := cylinderLength ((j:Rat)*((i:Rat)*q+r)+q) ((i:Rat)*q+r)
    let step (i j : Nat) := if i=1 ∧ j=1 then 0 else child i j
    have l : survivingMass M (m+1) q r ≤ c*survivingMass M 1 q r := by
      change digitSum _ M≤c*digitSum (fun i => digitSum (step i) M) M
      rw [←digitSum_scale]
      apply digitSum_le
      intro i hi _
      rw [←digitSum_scale]
      apply digitSum_le
      intro j hj _
      by_cases skip : i=1 ∧ j=1
      · simp [skip,step]
      · simp only [step,skip,if_false]
        let a := (i:Rat)*q+r
        have ap : 0<a := by have := Rat.mul_pos (rat_digit_positive i hi) hq; dsimp [a]; grind
        have j1 : (1:Rat)≤(j:Rat) := Rat.natCast_le_natCast.mpr hj
        have big := Rat.mul_le_mul_of_nonneg_right j1 (Rat.le_of_lt ap)
        apply ih <;> change _ <;> dsimp [child,a] at * <;> grind
    have b := Rat.mul_le_mul_of_nonneg_left (pair_sum_bound hq hr rq M hm) cp
    rw [Rat.pow_succ]
    change _≤(c*(7/8))*_
    grind only

#print axioms surviving_mass_bound

/-- The least nonnegative representatives of all roots at a single modulus. -/
def localRoots (d n : Int) : List Int :=
  ((List.range n.toNat).map fun (z : Nat) => (z : Int)).filter fun b => decide (n ∣ d-b^2)

theorem mem_localRoots {d n b : Int} : b∈localRoots d n ↔ 0≤b ∧ b<n ∧ n ∣ d-b^2 := by
  simp only [localRoots,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,root⟩; exact ⟨by omega,by omega,root⟩
  · rintro ⟨lo,hi,root⟩; exact ⟨⟨b.toNat,by omega,by omega⟩,root⟩

private theorem localRoots_nd (d n : Int) : (localRoots d n).Nodup := by
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  exact List.nodup_range.imp fun ne eq => ne (by omega)

private theorem congr_dvd {a b n : Int} : a%n=b%n ↔ n ∣ a-b :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.trans Int.dvd_iff_emod_eq_zero.symm

private theorem root_congr {d n a b : Int} (h : n ∣ a-b) (r : n ∣ d-a^2) : n ∣ d-b^2 := by
  obtain ⟨t,ht⟩ := h; obtain ⟨s,hs⟩ := r
  exact ⟨s+t*(a+b),by grind⟩

private theorem normalized_root {d n b : Int} (hn : 0<n) (r : n ∣ d-b^2) : b%n∈localRoots d n := by
  apply mem_localRoots.mpr
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hn,
    root_congr ⟨b/n,by have := Int.emod_add_mul_ediv b n; omega⟩ r⟩

private theorem prime_power_cancel {p a b : Int} (hp : Prime p) (unit : ¬p ∣ a)
    (j : Nat) (prod : p^j ∣ a*b) : p^j ∣ b := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    have pn : p ∣ p^(j+1) := ⟨p^j,Int.pow_succ' ..⟩
    obtain ⟨c,rfl⟩ := prime_cancel' hp unit (Int.dvd_trans pn prod)
    obtain ⟨v,hv⟩ := prod
    rw [Int.pow_succ'] at hv
    have div : p^j ∣ a*c := ⟨v,Int.eq_of_mul_eq_mul_left (a := p) (by have := hp.1; omega) (by grind)⟩
    obtain ⟨z,hz⟩ := ih div
    exact ⟨z,by rw [Int.pow_succ']; grind⟩

private theorem power_root_sign {p d x y : Int} (hp : Prime p) (odd : 2<p) (unit : ¬p ∣ d)
    (j : Nat) (hx : p^(j+1) ∣ d-x^2) (hy : p^(j+1) ∣ d-y^2) :
    p^(j+1) ∣ x-y ∨ p^(j+1) ∣ x+y := by
  let n := p^(j+1)
  have pn : p ∣ n := ⟨p^j,Int.pow_succ' ..⟩
  have der := root_derivative_unit hp odd unit (Int.dvd_trans pn hx)
  obtain ⟨u,hu⟩ := hx; obtain ⟨v,hv⟩ := hy
  have prod : n ∣ (x+y)*(x-y) := ⟨v-u,by dsimp [n]; grind⟩
  by_cases same : p ∣ x+y
  · have un : ¬p ∣ x-y := by
      rintro ⟨h,hh⟩; obtain ⟨g,hg⟩ := same
      exact der ⟨g+h,by grind⟩
    right; exact prime_power_cancel hp un _ (Int.mul_comm (x+y) (x-y) ▸ prod)
  · left; exact prime_power_cancel hp same _ prod

/-- Both lifts exist and these are all the roots of each positive power. -/
theorem roots_split_power {p d : Int} (hp : Prime p) (odd : 2<p) (sp : UnitSquareAt p d)
    (j : Nat) : (localRoots d (p^(j+1))).length=2 := by
  obtain ⟨unit,b,hb⟩ := sp
  have lift (i : Nat) : ∃ r : Int, p^(i+1) ∣ d-r^2 := by
    induction i with
    | zero => exact ⟨b,by simpa [Int.pow_one] using hb⟩
    | succ i ih =>
      obtain ⟨r,hr⟩ := ih
      obtain ⟨z,hz⟩ := lift_root_at_factor hp odd unit (show p ∣ p^(i+1) from ⟨p^i,Int.pow_succ' ..⟩) hr
      exact ⟨z,by rwa [Int.pow_succ p (i+1)]⟩
  obtain ⟨r,hr⟩ := lift j
  let n := p^(j+1)
  have hn : 0<n := Int.pow_pos (by omega)
  have pn : p ∣ n := ⟨p^j,Int.pow_succ' ..⟩
  have ne : r%n≠(-r)%n := by
    intro eq
    have h := Int.dvd_trans pn (congr_dvd.mp eq)
    exact root_derivative_unit hp odd unit (Int.dvd_trans pn hr) (by rwa [show 2*r=r-(-r) by grind])
  have nd : ([r%n,(-r)%n] : List Int).Nodup := by simp [ne]
  have perm := (List.perm_ext_iff_of_nodup (localRoots_nd d n) nd).mpr (by
    intro x
    constructor
    · intro hx
      obtain ⟨l,u,h⟩ := mem_localRoots.mp hx
      have fix := Int.emod_eq_of_lt l u
      rcases power_root_sign hp odd unit j h hr with a|a
      · exact List.mem_cons.mpr (Or.inl (fix ▸ congr_dvd.mpr a))
      · have h' : n ∣ x-(-r) := by simpa using a
        exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (fix ▸ congr_dvd.mpr h')))
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl)
      · exact normalized_root hn hr
      · exact normalized_root hn (by rwa [show (-r)^2=r^2 by grind]))
  exact perm.length_eq

private theorem roots_nil {d n : Int} (no : ∀ x : Int, ¬ n ∣ d-x^2) : localRoots d n=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun x hx => no x (mem_localRoots.mp hx).2.2

theorem roots_inert_power {p d : Int} (no : ¬∃ b : Int, p ∣ d-b^2) (j : Nat) :
    localRoots d (p^(j+1))=[] :=
  roots_nil fun x h => no ⟨x,Int.dvd_trans (show p ∣ p^(j+1) from ⟨p^j,Int.pow_succ' ..⟩) h⟩

theorem roots_ramified_prime {p d : Int} (hp : Prime p) (ram : p ∣ d) : localRoots d p=[0] := by
  have hp0 := hp.1
  have root_zero (x : Int) (h : p ∣ d-x^2) : p ∣ x := by
    by_cases un : p ∣ x
    · exact un
    · obtain ⟨z,hz⟩ := h; obtain ⟨s,hs⟩ := ram
      exact prime_cancel' hp un (show p ∣ x*x from ⟨s-z,by grind⟩)
  have perm := (List.perm_ext_iff_of_nodup (localRoots_nd d p) (show ([0]:List Int).Nodup by simp)).mpr (by
    intro x; simp only [List.mem_singleton]
    constructor
    · intro h
      obtain ⟨l,u,r⟩ := mem_localRoots.mp h
      have z := Int.emod_eq_zero_of_dvd (root_zero x r)
      rwa [Int.emod_eq_of_lt l u] at z
    · rintro rfl
      exact mem_localRoots.mpr ⟨by decide,by omega,by simpa using ram⟩)
  simpa using (List.perm_singleton.mp perm)

theorem roots_ramified_power {p d : Int} (hp : Prime p) (ram : p ∣ d) (sf : ¬p^2 ∣ d) (j : Nat) :
    localRoots d (p^(j+2))=[] := by
  apply roots_nil
  intro x h
  have sq : p^2 ∣ p^(j+2) := ⟨p^j,by rw [Int.pow_add]; grind⟩
  obtain ⟨s,hs⟩ := Int.dvd_trans sq h
  obtain ⟨u,hu⟩ := ram
  have r : p ∣ x*x := ⟨u-p*s,by grind⟩
  have rx : p ∣ x := by by_cases hx : p ∣ x; exact hx; exact prime_cancel' hp hx r
  obtain ⟨v,hv⟩ := rx
  exact sf ⟨s+v^2,by grind⟩

theorem roots_at_two (d : Int) : (localRoots d 2).length=1 := by
  have parity (z : Int) : 2 ∣ d-z^2 ↔ d%2=z%2 := by
    rw [←congr_dvd]
    have e := Int.mul_emod z z 2
    have h : z%2=0 ∨ z%2=1 := by omega
    rw [show z^2=z*z by grind,e]
    rcases h with h|h <;> rw [h] <;> omega
  have perm := (List.perm_ext_iff_of_nodup (localRoots_nd d 2) (show ([d%2] : List Int).Nodup by simp)).mpr (by
    intro x
    simp only [mem_localRoots,List.mem_singleton,parity]
    constructor
    · rintro ⟨l,u,e⟩; omega
    · rintro rfl; omega)
  exact perm.length_eq

theorem roots_at_two_higher {d : Int} (fund : d%4=2 ∨ d%4=3) (j : Nat) :
    localRoots d (2^(j+2))=[] := by
  apply roots_nil
  intro x h
  have div : (4:Int) ∣ 2^(j+2) := ⟨2^j,by rw [Int.pow_add]; grind⟩
  have eq := congr_dvd.mpr (Int.dvd_trans div h)
  have e := Int.mul_emod x x 4
  rw [show x*x=x^2 by grind] at e
  have h4 : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rcases h4 with a|a|a|a <;> rw [a] at e <;> omega

#print axioms roots_split_power
#print axioms roots_ramified_power
#print axioms roots_at_two_higher

private theorem combine_coprime_dvd {m n u v x : Int} (bez : m*u+n*v=1)
    (hm : m ∣ x) (hn : n ∣ x) : m*n ∣ x := by
  obtain ⟨a,ha⟩ := hm; obtain ⟨b,hb⟩ := hn
  refine ⟨u*b+v*a,?_⟩
  calc x = (m*u+n*v)*x := by rw [bez]; simp
       _ = (m*n)*(u*b+v*a) := by
         rw [Int.add_mul,show m*u*x=m*u*(n*b) by rw [←hb],show n*v*x=n*v*(m*a) by rw [←ha]]; grind

private theorem gcd_coefficients (m n : Nat) : ∃ u v : Int, (m:Int)*u+(n:Int)*v=Nat.gcd m n := by
  by_cases hm : m=0
  · subst m; exact ⟨0,1,by simp⟩
  obtain ⟨u,v,h⟩ := gcd_coefficients (n%m) m
  have e : (n%m : Nat) + m*(n/m)=n := Nat.mod_add_div .. 
  have e' := congrArg (fun j : Nat => (j : Int)) e
  simp only [Int.natCast_add,Int.natCast_mul] at e'
  refine ⟨v-(n/m : Nat)*u,u,?_⟩
  rw [Nat.gcd_rec,←h,←e']
  grind
termination_by m
decreasing_by exact Nat.mod_lt _ (by omega)

private theorem roots_crt_bezout {d m n u v : Int} (hm : 0<m) (hn : 0<n) (bez : m*u+n*v=1) :
    (localRoots d (m*n)).length=(localRoots d m).length*(localRoots d n).length := by
  let f (x : Int) := (x%m,x%n)
  let xs := localRoots d (m*n)
  let ys := cartRows (localRoots d m) (localRoots d n)
  have mp := Int.mul_pos hm hn
  have fm : m ∣ m*n := ⟨n,rfl⟩
  have fn : n ∣ m*n := ⟨m,Int.mul_comm ..⟩
  have nd : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply (localRoots_nd d (m*n)).imp_of_mem
    intro a b ha hb ne eq
    have e₁ := congr_dvd.mp (congrArg Prod.fst eq)
    have e₂ := congr_dvd.mp (congrArg Prod.snd eq)
    have e := congr_dvd.mpr (combine_coprime_dvd bez e₁ e₂)
    obtain ⟨la,ua,_⟩ := mem_localRoots.mp ha
    obtain ⟨lb,ub,_⟩ := mem_localRoots.mp hb
    exact ne (by simpa only [Int.emod_eq_of_lt la ua,Int.emod_eq_of_lt lb ub] using e)
  have nd' : ys.Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _; apply List.pairwise_map.mpr
      exact (localRoots_nd d n).imp fun ne eq => ne (congrArg Prod.snd eq)
    · apply (localRoots_nd d m).imp
      intro a b ne x hx y hy eq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Prod.fst eq)
  have perm := (List.perm_ext_iff_of_nodup nd nd').mpr (by
    intro pair
    rcases pair with ⟨a,b⟩
    rw [List.mem_map,cart_mem]
    constructor
    · rintro ⟨x,hx,eq⟩
      have r := (mem_localRoots.mp hx).2.2
      have l := congrArg Prod.fst eq; have h := congrArg Prod.snd eq
      change x%m=a at l; change x%n=b at h; subst a; subst b
      exact ⟨normalized_root hm (Int.dvd_trans fm r),normalized_root hn (Int.dvd_trans fn r)⟩
    · rintro ⟨h₁,h₂⟩
      obtain ⟨la,ua,ra⟩ := mem_localRoots.mp h₁
      obtain ⟨lb,ub,rb⟩ := mem_localRoots.mp h₂
      let x := a+(b-a)*(m*u)
      have xa : m ∣ x-a := ⟨(b-a)*u,by dsimp [x]; grind⟩
      have xb : n ∣ x-b := ⟨(a-b)*v,by
        have := congrArg (fun z : Int => (b-a)*z) bez
        dsimp [x]; grind⟩
      have xroot : m*n ∣ d-x^2 := combine_coprime_dvd bez
        (root_congr (by obtain ⟨s,hs⟩ := xa; exact ⟨-s,by grind⟩ : m ∣ a-x) ra)
        (root_congr (by obtain ⟨s,hs⟩ := xb; exact ⟨-s,by grind⟩ : n ∣ b-x) rb)
      refine ⟨x%(m*n),normalized_root mp xroot,?_⟩
      have red : m*n ∣ x%(m*n)-x := congr_dvd.mp (Int.emod_emod ..)
      have reduce (t : Int) (ft : t ∣ m*n) (c : Int) (hc : t ∣ x-c) (lo : 0≤c) (hi : c<t) :
          (x%(m*n))%t=c := by
        have sum := Int.dvd_add (Int.dvd_trans ft red) hc
        have eq := congr_dvd.mpr (show t ∣ x%(m*n)-c by rwa [show x%(m*n)-x+(x-c)=x%(m*n)-c by omega] at sum)
        rwa [Int.emod_eq_of_lt lo hi] at eq
      exact Prod.ext (reduce _ fm _ xa la ua) (reduce _ fn _ xb lb ub))
  simpa [xs,ys,cart_len] using perm.length_eq

theorem localRoots_multiplicative (d : Int) (m n : Nat) (hm : 0<m) (hn : 0<n) (cop : m.gcd n=1) :
    (localRoots d ((m:Int)*n)).length=(localRoots d m).length*(localRoots d n).length := by
  obtain ⟨u,v,h⟩ := gcd_coefficients m n
  exact roots_crt_bezout (by omega) (by omega) (by simpa [cop] using h)

theorem statement_of_root_density_and_missed_bound (density : RootDensityLower) (upper : MissedSizeUpper) :
    Statement := statement_of_size_bounds (reduced_lower_of_root_density density) upper

#print axioms localRoots_multiplicative
#print axioms statement_of_root_density_and_missed_bound

/-- Local sign for the positive fundamental discriminant 4d. -/
noncomputable def splittingSign (d p : Int) : Int := by
  classical
  exact if p=2 ∨ p ∣ d then 0 else if ∃ b : Int, p ∣ d-b^2 then 1 else -1

private theorem squarefree_excludes_square {d : Nat} (sf : SquarefreeNat d) {p : Int} (hp : 1<p) :
    ¬ p^2 ∣ (d:Int) := by
  rintro ⟨v,hv⟩
  have h := congrArg Int.natAbs hv
  simp only [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow] at h
  have small := sf _ _ h
  have e := Int.le_natAbs (a := p)
  omega

/-- At each prime p the coefficient of its j+1 power is
χ(p)^j(1+χ(p)). This includes 2 and the prime divisors of d. -/
theorem prime_power_root_coefficient {d : Nat} (sf : SquarefreeNat d) (fund : d%4=2 ∨ d%4=3)
    (p : Int) (hp : Prime p) (j : Nat) :
    ((localRoots d (p^(j+1))).length : Int)=(splittingSign d p)^j*(1+splittingSign d p) := by
  classical
  by_cases two : p=2
  · subst p; simp only [splittingSign, true_or, if_true]
    cases j with
    | zero => simp [Int.pow_one,roots_at_two]
    | succ j =>
      rw [roots_at_two_higher (d := (d:Int)) (by omega) j]
      simp [Int.pow_succ]
  have odd : 2<p := by have := hp.1; omega
  by_cases ram : p ∣ (d:Int)
  · simp only [splittingSign,ram,or_true,if_true]
    cases j with
    | zero => simp [Int.pow_one,roots_ramified_prime hp ram]
    | succ j =>
      rw [roots_ramified_power hp ram (squarefree_excludes_square sf hp.1) j]
      simp [Int.pow_succ]
  by_cases split : ∃ b : Int, p ∣ (d:Int)-b^2
  · rw [roots_split_power hp odd ⟨ram,split⟩ j]
    simp [splittingSign,two,ram,split,Int.one_pow]
  · rw [roots_inert_power split j]
    simp [splittingSign,two,ram,split]

/-- The summatory function in the finite root comparison uses exactly these
local-root coefficients. The term at modulus zero is empty. -/
theorem rootTable_length_sum (d X : Nat) :
    (rootTable d X).length=((List.range (X+1)).map fun n : Nat => (localRoots d n).length).sum := by
  simp [rootTable,List.length_flatMap,localRoots,List.filter_map,Function.comp_def]

#print axioms prime_power_root_coefficient
#print axioms rootTable_length_sum

private def entry (H : PairMatrix) (i j : Bool) : Int :=
  if i then (if j then H.e else H.c) else (if j then H.b else H.a)
private def eps (i j : Bool) : Int := if i=j then 0 else if i then -1 else 1
private def pairing (G H : PairMatrix) : Int := G.a*H.a+G.b*H.b+G.c*H.c+G.e*H.e
private def plusM (X Y : PairMatrix) : PairMatrix := ⟨X.a+Y.a,X.b+Y.b,X.c+Y.c,X.e+Y.e⟩
private def minusM (X Y : PairMatrix) : PairMatrix := plusM X (pscale (-1) Y)
private def oneM : PairMatrix := ⟨1,0,0,1⟩

/-- Cross minors of H and MH, for an integral intertwiner MH=HN. -/
private theorem mixed_entry_minor {M H N : PairMatrix} (comm : pmul M H=pmul H N)
    (i j k l : Bool) : pdet H ∣ entry H i j*entry (pmul M H) k l-entry (pmul M H) i j*entry H k l := by
  let a := eps i k*(if j then -entry N false l else entry N true l)
  let b := eps j l*(if k then -entry M i false else entry M i true)
  have first : entry H i j*entry (pmul M H) k l-entry H k j*entry (pmul M H) i l=pdet H*a := by
    rw [comm]
    cases i <;> cases k <;> cases j <;> cases l <;> simp [entry,pmul,pdet,a,eps] <;> grind only
  have second : entry H k j*entry (pmul M H) i l-entry (pmul M H) i j*entry H k l=pdet H*b := by
    cases i <;> cases k <;> cases j <;> cases l <;> simp [entry,pmul,pdet,b,eps] <;> grind only
  exact ⟨a+b,by grind only⟩

private theorem matrix_ext' {X Y : PairMatrix} (ha : X.a=Y.a) (hb : X.b=Y.b)
    (hc : X.c=Y.c) (he : X.e=Y.e) : X=Y := by cases X; cases Y; simp_all

private theorem scalar_on_image {M H N G : PairMatrix} (comm : pmul M H=pmul H N) (prim : pairing G H=1) :
    ∃ z : Int, ∃ E : PairMatrix, pmul M H=plusM (pscale z H) (pscale (pdet H) E) := by
  let B := pmul M H
  let z := pairing G B
  have each (k l : Bool) : pdet H ∣ entry B k l-z*entry H k l := by
    obtain ⟨a,ha⟩ := mixed_entry_minor comm false false k l
    obtain ⟨b,hb⟩ := mixed_entry_minor comm false true k l
    obtain ⟨c,hc⟩ := mixed_entry_minor comm true false k l
    obtain ⟨e,he⟩ := mixed_entry_minor comm true true k l
    change entry H false false*entry B k l-entry B false false*entry H k l=_ at ha
    change entry H false true*entry B k l-entry B false true*entry H k l=_ at hb
    change entry H true false*entry B k l-entry B true false*entry H k l=_ at hc
    change entry H true true*entry B k l-entry B true true*entry H k l=_ at he
    have norm := congrArg (fun x : Int => x*entry B k l) prim
    refine ⟨G.a*a+G.b*b+G.c*c+G.e*e,?_⟩
    calc entry B k l-z*entry H k l =
          G.a*(entry H false false*entry B k l-entry B false false*entry H k l)+
          G.b*(entry H false true*entry B k l-entry B false true*entry H k l)+
          G.c*(entry H true false*entry B k l-entry B true false*entry H k l)+
          G.e*(entry H true true*entry B k l-entry B true true*entry H k l) := by
            simp only [entry, Bool.false_eq_true,if_false,if_true, z,pairing] at norm ⊢
            grind only
         _ = _ := by rw [ha,hb,hc,he]; grind only
  obtain ⟨a,ha⟩ := each false false; obtain ⟨b,hb⟩ := each false true
  obtain ⟨c,hc⟩ := each true false; obtain ⟨e,he⟩ := each true true
  refine ⟨z,⟨a,b,c,e⟩,?_⟩
  change B=_
  simp only [entry,Bool.false_eq_true,if_false,if_true] at ha hb hc he
  apply matrix_ext' <;> dsimp only [plusM,pscale] <;> omega

private theorem matrix_pairing_factor {a t : Int} {H G E : PairMatrix}
    (prim : pairing G H=1) (eq : pscale a H=pscale t E) : t ∣ a := by
  have h := congrArg (pairing G) eq
  exact ⟨pairing G E,by
    have v := congrArg (fun n : Int => a*n) prim
    dsimp [pairing,pscale] at h v ⊢; grind only⟩

private theorem matrix_square_root {d z t : Int} {M H G E : PairMatrix}
    (sq : pmul M M=pscale d oneM) (r : pmul M H=plusM (pscale z H) (pscale t E))
    (prim : pairing G H=1) : t ∣ d-z^2 := by
  have h := pmul_assoc M M H
  rw [sq,r] at h
  have dist (M H E : PairMatrix) : pmul M (plusM (pscale z H) (pscale t E))=
      plusM (pscale z (pmul M H)) (pscale t (pmul M E)) := by
    simp [pmul,plusM,pscale]; grind only
  rw [dist,r] at h
  apply matrix_pairing_factor prim (E := plusM (pscale z E) (pmul M E))
  simp only [pmul,plusM,pscale,oneM,PairMatrix.mk.injEq] at h ⊢
  obtain ⟨ha,hb,hc,he⟩ := h
  simp only [Int.mul_one,Int.zero_mul,Int.mul_zero,Int.zero_add,Int.add_zero] at ha hb hc he
  have move (x y w : Int) (eq : d*x=z*(z*x+t*y)+t*w) : (d-z^2)*x=t*(z*y+w) := by
    rw [Int.sub_mul,eq]; grind only
  exact ⟨move _ _ _ ha,move _ _ _ hb,move _ _ _ hc,move _ _ _ he⟩

private theorem matrix_index_det {M N H G : PairMatrix} {z w t : Int} {E F : PairMatrix}
    (m : pmul M H=plusM (pscale z H) (pscale t E))
    (n : pmul N H=plusM (pscale w H) (pscale t F)) (prim : pairing G H=1) :
    t ∣ pdet (minusM (pmul M N) (pmul N M)) := by
  let C := minusM (pmul M N) (pmul N M)
  have dist (A X Y : PairMatrix) (i j : Int) : pmul A (plusM (pscale i X) (pscale j Y))=
      plusM (pscale i (pmul A X)) (pscale j (pmul A Y)) := by
    simp [pmul,plusM,pscale]; grind only
  let K := plusM (minusM (pscale w E) (pscale z F)) (minusM (pmul M F) (pmul N E))
  have ch : pmul C H=pscale t K := by
    have exp : pmul C H=minusM (pmul M (pmul N H)) (pmul N (pmul M H)) := by
      simp [C,minusM,plusM,pscale,pmul]; grind only
    rw [exp,n,m,dist,dist,m,n]
    simp [K,minusM,plusM,pscale]; grind only
  have h := congrArg (pmul (adj C)) ch
  change t ∣ pdet C
  apply matrix_pairing_factor prim (E := pmul (adj C) K)
  dsimp [pmul,adj,pscale,pdet] at h ⊢
  simp only [PairMatrix.mk.injEq] at h ⊢
  obtain ⟨_,_,_,_⟩ := h; grind only

/-- A primitive simultaneous intertwiner supplies both an index dividing
the commutator determinant and a root at that index, without Smith form. -/
private theorem primitive_index_root {d A P Q a p q : Int} {H G M' N' : PairMatrix}
    (f : P^2+A*Q=d) (g : p^2+a*q=d) (prim : pairing G H=1)
    (rel : pmul (packetMatrix A P Q) H=pmul H M')
    (rel' : pmul (packetMatrix a p q) H=pmul H N') :
    pdet H ∣ 4*d^2-(pairTrace A P Q a p q)^2 ∧ ∃ z : Int, pdet H ∣ d-z^2 ∧
      ∃ E : PairMatrix, pmul (packetMatrix A P Q) H=plusM (pscale z H) (pscale (pdet H) E) := by
  obtain ⟨z,E,eq⟩ := scalar_on_image rel prim
  obtain ⟨w,F,eq'⟩ := scalar_on_image rel' prim
  have div := matrix_index_det eq eq' prim
  have det : pdet (minusM (pmul (packetMatrix A P Q) (packetMatrix a p q))
      (pmul (packetMatrix a p q) (packetMatrix A P Q))) = 4*d^2-(pairTrace A P Q a p q)^2 := by
    rw [←pair_commutator_det f g]; dsimp [pdet,minusM,pmul,plusM,pscale,packetMatrix]; grind only
  have sq : pmul (packetMatrix A P Q) (packetMatrix A P Q)=pscale d oneM := by
    dsimp [pmul,pscale,packetMatrix,oneM]; simp only [PairMatrix.mk.injEq]; grind only
  exact ⟨det ▸ div,z,matrix_square_root sq eq prim,E,eq⟩

private theorem signed_gcd_coeff (a b : Int) : ∃ u v : Int, u*a+v*b=Int.gcd a b := by
  obtain ⟨u,v,h⟩ := gcd_coefficients a.natAbs b.natAbs
  refine ⟨u*a.sign,v*b.sign,?_⟩
  rw [Int.mul_assoc,Int.mul_assoc,Int.sign_mul_self,Int.sign_mul_self,Int.gcd_eq_natAbs_gcd_natAbs]
  grind only

private theorem content_decomposition (H : PairMatrix) : ∃ s : Nat, ∃ K G : PairMatrix,
    H=pscale s K ∧ pairing G H=(s:Int) := by
  let u := Int.gcd H.a H.b
  let v := Int.gcd H.c H.e
  let s := Nat.gcd u v
  obtain ⟨i,j,h⟩ := signed_gcd_coeff H.a H.b
  obtain ⟨k,l,h'⟩ := signed_gcd_coeff H.c H.e
  obtain ⟨r,t,ht⟩ := gcd_coefficients u v
  change i*H.a+j*H.b=(u:Int) at h; change k*H.c+l*H.e=(v:Int) at h'
  change (u:Int)*r+(v:Int)*t=(s:Int) at ht
  have su : (s:Int) ∣ u := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left ..)
  have sv : (s:Int) ∣ v := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right ..)
  obtain ⟨a,ha⟩ := Int.dvd_trans su (Int.gcd_dvd_left H.a H.b)
  obtain ⟨b,hb⟩ := Int.dvd_trans su (Int.gcd_dvd_right H.a H.b)
  obtain ⟨c,hc⟩ := Int.dvd_trans sv (Int.gcd_dvd_left H.c H.e)
  obtain ⟨e,he⟩ := Int.dvd_trans sv (Int.gcd_dvd_right H.c H.e)
  refine ⟨s,⟨a,b,c,e⟩,⟨i*r,j*r,k*t,l*t⟩,matrix_ext' ha hb hc he,?_⟩
  change _+_+_+_=(s:Int)
  rw [←ht,←h,←h']; dsimp only [pairing]; grind only

private theorem shifted_packet_primitive {d : Nat} {A P Q : Int} (f : P^2+A*Q=(d:Int))
    (_ha : 0<A) (fund : d%4=2 ∨ d%4=3) (sf : SquarefreeNat d) (z : Int) :
    ∃ G : PairMatrix, pairing G (minusM (packetMatrix A P Q) (pscale z oneM))=1 := by
  let H := minusM (packetMatrix A P Q) (pscale z oneM)
  obtain ⟨s,K,G,scale,g⟩ := content_decomposition H
  have a := congrArg PairMatrix.a scale; have b := congrArg PairMatrix.b scale
  have c := congrArg PairMatrix.c scale; have e := congrArg PairMatrix.e scale
  simp [H,packetMatrix,minusM,plusM,pscale,oneM] at a b c e
  by_cases even : s%2=0
  · let n : Int := (s/2 : Nat)
    have l : (s:Int)=2*n := by dsimp [n]; omega
    have sq : P^2%4=0 ∨ P^2%4=1 := by
      have h := Int.mul_emod P P 4; rw [show P*P=P^2 by grind] at h
      have cases : P%4=0 ∨ P%4=1 ∨ P%4=2 ∨ P%4=3 := by omega
      rcases cases with h'|h'|h'|h' <;> rw [h'] at h <;> omega
    have eq : (d:Int)=P^2+4*(n^2*K.c*K.b) := by rw [←f,c,b,l]; grind only
    omega
  · have odd : (s:Int)=2*(s/2 : Nat)+1 := by omega
    have val : 2*P=(s:Int)*(K.a-K.e) := by grind only
    let p := P-(s/2 : Nat)*(K.a-K.e)
    have hp : P=(s:Int)*p := by
      dsimp [p]
      calc P = ((s:Int)-2*(s/2 : Nat))*P := by
             have h : (s:Int)-2*(s/2 : Nat)=1 := by omega
             rw [h,Int.one_mul]
           _ = (s:Int)*P-(s/2 : Nat)*(2*P) := by grind only
           _ = _ := by rw [val]; grind only
    have eq : (d:Int)=(s:Int)^2*(p^2+K.c*K.b) := by rw [←f,c,b,hp]; grind only
    have n := congrArg Int.natAbs eq
    simp only [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow] at n
    have small := sf _ _ n
    exact ⟨G,by change pairing G H=1; omega⟩

private def columns (H K : PairMatrix) (i j : Bool) : PairMatrix :=
  ⟨entry H false i,entry K false j,entry H true i,entry K true j⟩

/-- Two columns in the kernel modulo t of a primitive matrix have determinant
divisible by t. Multiply the two-column equation by its adjugate. -/
private theorem kernel_minor {D H K U V G : PairMatrix} {t : Int} (prim : pairing G D=1)
    (h : pmul D H=pscale t U) (k : pmul D K=pscale t V) (i j : Bool) :
    t ∣ pdet (columns H K i j) := by
  let C := columns H K i j
  let E := columns U V i j
  have eq : pmul D C=pscale t E := by
    simp only [pmul,pscale,PairMatrix.mk.injEq] at h k
    obtain ⟨_,_,_,_⟩ := h; obtain ⟨_,_,_,_⟩ := k
    cases i <;> cases j <;> simp [C,E,columns,entry,pmul,pscale] <;> grind only
  have id : pmul (pmul D C) (adj C)=pscale (pdet C) D := by
    simp [pmul,adj,pscale,pdet]; grind only
  rw [eq] at id
  apply matrix_pairing_factor prim (E := pmul E (adj C))
  rw [←id]; simp [pmul,pscale]; grind only

private theorem strip_scalar {M H E : PairMatrix} {z t : Int}
    (rel : pmul M H=plusM (pscale z H) (pscale t E)) :
    pmul (minusM M (pscale z oneM)) H=pscale t E := by
  have dist : pmul (minusM M (pscale z oneM)) H=minusM (pmul M H) (pscale z H) := by
    simp [minusM,oneM,plusM,pscale,pmul]; grind only
  rw [dist,rel]; simp [minusM,plusM,pscale]; grind only

private theorem same_root_lattice {D H K G E F : PairMatrix} {t : Int} (prim : pairing G D=1)
    (hn : pdet H=t) (nz : t≠0) (kn : pdet K=t ∨ pdet K= -t)
    (h : pmul D H=pscale t E) (k : pmul D K=pscale t F) :
    ∃ W : PairMatrix, (pdet W=1 ∨ pdet W= -1) ∧ K=pmul H W := by
  obtain ⟨a,ha⟩ := kernel_minor prim h k true false
  obtain ⟨b,hb⟩ := kernel_minor prim h k true true
  obtain ⟨c,hc⟩ := kernel_minor prim h k false false
  obtain ⟨e,he⟩ := kernel_minor prim h k false true
  let W : PairMatrix := ⟨-a,-b,c,e⟩
  have adjK : pmul (adj H) K=pscale t W := by
    simp only [entry,columns,pdet,if_false,if_true,Bool.false_eq_true] at ha hb hc he
    simp [pmul,adj,W,pscale]; grind only
  have id : pmul H (pmul (adj H) K)=pscale (pdet H) K := by simp [adj,pmul,pscale,pdet]; grind only
  rw [adjK,hn] at id
  have scale : pscale t (pmul H W)=pscale t K := by
    rw [←id]; simp [pscale,pmul]; grind only
  have eq : K=pmul H W := by
    apply matrix_ext'
    all_goals
      first | exact (Int.eq_of_mul_eq_mul_left nz (congrArg PairMatrix.a scale)).symm
            | exact (Int.eq_of_mul_eq_mul_left nz (congrArg PairMatrix.b scale)).symm
            | exact (Int.eq_of_mul_eq_mul_left nz (congrArg PairMatrix.c scale)).symm
            | exact (Int.eq_of_mul_eq_mul_left nz (congrArg PairMatrix.e scale)).symm
  have q := congrArg pdet eq
  rw [det_mul,hn] at q
  refine ⟨W,?_,eq⟩
  rcases kn with kn|kn
  · exact Or.inl (Int.eq_of_mul_eq_mul_left (a := t) nz (by grind only))
  · exact Or.inr (Int.eq_of_mul_eq_mul_left (a := t) nz (by grind only))


private theorem cancel_left_matrix {H X Y : PairMatrix} (nz : pdet H≠0) (eq : pmul H X=pmul H Y) : X=Y := by
  have s (X : PairMatrix) : pmul (adj H) (pmul H X)=pscale (pdet H) X := by
    simp [adj,pmul,pscale,pdet]; grind only
  have h := congrArg (pmul (adj H)) eq
  change pmul (adj H) (pmul H X)=pmul (adj H) (pmul H Y) at h
  rw [s,s] at h
  exact matrix_ext' (Int.eq_of_mul_eq_mul_left nz (congrArg PairMatrix.a h))
    (Int.eq_of_mul_eq_mul_left nz (congrArg PairMatrix.b h))
    (Int.eq_of_mul_eq_mul_left nz (congrArg PairMatrix.c h))
    (Int.eq_of_mul_eq_mul_left nz (congrArg PairMatrix.e h))

private def tripleMatrix (f : FormTriple) := packetMatrix f.1 f.2.1 f.2.2
def tripleTrace (f g : FormTriple) := pairTrace f.1 f.2.1 f.2.2 g.1 g.2.1 g.2.2
def reducedTriple (d : Int) (f : FormTriple) := CFReduced d f.1 f.2.1 f.2.2

private theorem primitive_intertwiner {d : Int} {f g f' g' : FormTriple}
    (ns : ¬∃ z : Int, z^2=d) (hf : reducedTriple d f) (hg : reducedTriple d g)
    (uf : reducedTriple d f') (ug : reducedTriple d g') (tr : tripleTrace f g=tripleTrace f' g') :
    ∃ K B : PairMatrix, pdet K≠0 ∧ pairing B K=1 ∧ pmul (tripleMatrix f) K=pmul K (tripleMatrix f') ∧
      pmul (tripleMatrix g) K=pmul K (tripleMatrix g') := by
  obtain ⟨a,b,c,e,nd,r₁,r₂,r₃,r₄,s₁,s₂,s₃,s₄⟩ := pair_rational_conjugacy ns
     (by have := hf.2.1; omega) (by have := uf.2.1; omega) hf.1 hg.1 uf.1 ug.1 tr
  let H : PairMatrix := ⟨a,b,c,e⟩
  have n : pdet H≠0 := nd
  have r : pmul (tripleMatrix f) H=pmul H (tripleMatrix f') := matrix_ext' (by simpa [H,pmul,tripleMatrix,packetMatrix] using r₁)
    (by simpa [H,pmul,tripleMatrix,packetMatrix,Int.sub_eq_add_neg,Int.mul_neg,Int.neg_mul] using r₂)
    (by simpa [H,pmul,tripleMatrix,packetMatrix,Int.sub_eq_add_neg,Int.mul_neg,Int.neg_mul] using r₃)
    (by simpa [H,pmul,tripleMatrix,packetMatrix,Int.sub_eq_add_neg,Int.mul_neg,Int.neg_mul] using r₄)
  have s : pmul (tripleMatrix g) H=pmul H (tripleMatrix g') := by
    apply matrix_ext' <;> dsimp [H,pmul,tripleMatrix,packetMatrix] <;> grind only
  obtain ⟨t,K,B,scale,bez⟩ := content_decomposition H
  have determinant : pdet H=(t:Int)^2*pdet K := by rw [scale]; simp [pdet,pscale]; grind only
  have tn : (t:Int)≠0 := by intro z; rw [z] at determinant; grind only
  have norm : pairing B K=1 := by
    rw [scale] at bez
    apply Int.eq_of_mul_eq_mul_left tn
    calc (t:Int)*pairing B K=pairing B (pscale t K) := by dsimp [pairing,pscale]; grind only
         _ =(t:Int)*1 := by rw [bez,Int.mul_one]
  have cancel (F G : PairMatrix) (eq : pmul F H=pmul H G) : pmul F K=pmul K G := by
    rw [scale] at eq
    have h : pscale t (pmul F K)=pscale t (pmul K G) := by
      have l : pscale t (pmul F K)=pmul F (pscale t K) := by simp [pscale,pmul]; grind only
      have rr : pscale t (pmul K G)=pmul (pscale t K) G := by simp [pscale,pmul]; grind only
      rw [l,rr,eq]
    exact matrix_ext' (Int.eq_of_mul_eq_mul_left tn (congrArg PairMatrix.a h))
      (Int.eq_of_mul_eq_mul_left tn (congrArg PairMatrix.b h))
      (Int.eq_of_mul_eq_mul_left tn (congrArg PairMatrix.c h))
      (Int.eq_of_mul_eq_mul_left tn (congrArg PairMatrix.e h))
  exact ⟨K,B,by intro z; rw [z] at determinant; grind only,norm,cancel _ _ r,cancel _ _ s⟩

private def LatticeLabel (f g f' g' : FormTriple) (t z : Int) : Prop :=
  ∃ H E : PairMatrix, pdet H=t ∧ pmul (tripleMatrix f) H=pmul H (tripleMatrix f') ∧
    pmul (tripleMatrix g) H=pmul H (tripleMatrix g') ∧
    pmul (tripleMatrix f) H=plusM (pscale z H) (pscale t E)

private theorem lattice_label_exists {d : Int} {f g f' g' : FormTriple}
    (ns : ¬∃ s : Int, s^2=d) (hf : reducedTriple d f) (hg : reducedTriple d g)
    (uf : reducedTriple d f') (ug : reducedTriple d g') (tr : tripleTrace f g=tripleTrace f' g') :
    ∃ t z : Int, t≠0 ∧ t ∣ 4*d^2-(tripleTrace f g)^2 ∧
      z∈localRoots d t.natAbs ∧ LatticeLabel f g f' g' t z := by
  obtain ⟨H,B,nd,bez,m,n⟩ := primitive_intertwiner ns hf hg uf ug tr
  obtain ⟨div,z,root,E,eq⟩ := primitive_index_root hf.1 hg.1 bez m n
  let t := pdet H
  let w := z%t
  let C := plusM E (pscale (z/t) H)
  have shift : z-w=t*(z/t) := by dsimp [w]; have := Int.emod_add_mul_ediv z t; omega
  have eq' : pmul (tripleMatrix f) H=plusM (pscale w H) (pscale t C) := by
    rw [show pmul (tripleMatrix f) H=plusM (pscale z H) (pscale t E) from eq]
    have add : z=w+t*(z/t) := by omega
    have adjust (a b : Int) : z*a+t*b=w*a+t*(b+(z/t)*a) := by
      calc z*a+t*b = (w+t*(z/t))*a+t*b := by rw [←add]
           _ = _ := by grind only
    apply matrix_ext' <;> exact adjust _ _
  have rt : t ∣ d-w^2 := by
    obtain ⟨v,hv⟩ := root
    refine ⟨v+(z/t)*(z+w),?_⟩
    calc d-w^2 = (d-z^2)+(z-w)*(z+w) := by grind only
         _ = _ := by rw [hv,shift]; change t*v+(t*(z/t))*(z+w)=_; grind only
  have ab : (t.natAbs:Int) ∣ d-w^2 := by
    rcases Int.natAbs_eq t with h|h
    · rwa [←h]
    · rwa [h,Int.neg_dvd] at rt
  have positive : 0≤w := Int.emod_nonneg _ nd
  have up : w<(t.natAbs:Int) := Int.emod_lt _ nd
  exact ⟨t,w,nd,div,mem_localRoots.mpr ⟨positive,up,ab⟩,H,C,rfl,m,n,eq'⟩

private theorem to_changed {f g : FormTriple} {W : PairMatrix} (unit : pdet W=1 ∨ pdet W= -1)
    (r : pmul (tripleMatrix f) W=pmul W (tripleMatrix g)) :
    g=changedForm f.1 f.2.1 f.2.2 ((W.a,W.c),(W.b,W.e)) := by
  have strip : pmul (adj W) (pmul W (tripleMatrix g))=pscale (pdet W) (tripleMatrix g) := by
    simp [pmul,adj,pscale,pdet]; grind only
  rw [←r] at strip
  rcases f with ⟨A,P,Q⟩; rcases g with ⟨a,p,q⟩
  rcases unit with u|u <;> rw [u] at strip <;>
    simp only [tripleMatrix,packetMatrix,pmul,adj,pscale,PairMatrix.mk.injEq] at strip <;>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := strip <;>
    simp [changedForm,basisDet,formPolar,formValue,show W.a*W.e-W.c*W.b=pdet W by dsimp [pdet]; grind only,u] <;> grind only

private theorem lattice_label_unique {d : Nat} {f g f₁ g₁ f₂ g₂ : FormTriple} {t z : Int}
    (hf : reducedTriple d f) (fund : d%4=2 ∨ d%4=3) (sf : SquarefreeNat d) (nd : t≠0)
    (l₁ : LatticeLabel f g f₁ g₁ t z) (l₂ : LatticeLabel f g f₂ g₂ t z) :
    ∃ w : IntegralBasisPair, (basisDet w=1 ∨ basisDet w= -1) ∧
      (f₂,g₂)=(changedForm f₁.1 f₁.2.1 f₁.2.2 w,changedForm g₁.1 g₁.2.1 g₁.2.2 w) := by
  obtain ⟨H,E,ht,h₁,h₂,h⟩ := l₁
  obtain ⟨K,F,kt,k₁,k₂,k⟩ := l₂
  obtain ⟨B,bez⟩ := shifted_packet_primitive hf.1 hf.2.1 fund sf z
  obtain ⟨W,unit,eq⟩ := same_root_lattice bez ht nd (Or.inl kt) (strip_scalar h) (strip_scalar k)
  have change_basis (X Y Z : PairMatrix) (a : pmul X H=pmul H Y) (b : pmul X K=pmul K Z) :
      pmul Y W=pmul W Z := by
    apply cancel_left_matrix (ht ▸ nd : pdet H≠0)
    rw [←pmul_assoc,←a,pmul_assoc,←eq,b,eq,pmul_assoc]
  have e₁ := to_changed unit (change_basis _ _ _ h₁ k₁)
  have e₂ := to_changed unit (change_basis _ _ _ h₂ k₂)
  refine ⟨((W.a,W.c),(W.b,W.e)),?_,Prod.ext e₁ e₂⟩
  simpa [basisDet,pdet,Int.mul_comm] using unit


def divisorRootCount (d : Int) (D : Nat) : Nat :=
  (((List.range (D+1)).filter fun t => decide (t ∣ D)).map fun t : Nat => (localRoots d t).length).sum

private def traceLabels (d : Int) (D : Nat) : List (Int × Int) :=
  ((List.range (D+1)).filter fun t => decide (t ∣ D)).flatMap fun (t : Nat) =>
    (localRoots d t).flatMap fun z => [((t:Int),z),(-(t:Int),z)]

private theorem traceLabels_length (d : Int) (D : Nat) : (traceLabels d D).length=2*divisorRootCount d D := by
  have two (xs : List Int) (t : Int) :
      (xs.flatMap fun z => [(t,z),(-t,z)]).length=2*xs.length := by
    induction xs with
    | nil => simp
    | cons z xs ih => simp [ih]; omega
  generalize eq : ((List.range (D+1)).filter fun t => decide (t ∣ D))=ds
  unfold traceLabels divisorRootCount
  rw [eq]
  clear eq
  induction ds with
  | nil => simp
  | cons t ds ih =>
    simp only [List.flatMap_cons,List.length_append,two,List.map_cons,List.sum_cons]
    have h := ih
    grind only

private theorem mem_traceLabels {d D t z : Int} (nz : D≠0) (div : t ∣ D)
    (root : z∈localRoots d t.natAbs) : (t,z)∈traceLabels d D.natAbs := by
  apply List.mem_flatMap.mpr
  have dvd := Int.natAbs_dvd_natAbs.mpr div
  refine ⟨t.natAbs,List.mem_filter.mpr ⟨List.mem_range.mpr (by
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) dvd; omega),decide_eq_true dvd⟩,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨z,root,?_⟩
  rcases Int.natAbs_eq t with h|h <;> simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,and_true] <;> omega

/-- All ordered pairs of a given mixed trace. Every integral orbit is
accounted for by a signed divisor and one square root at that divisor. -/
theorem fixed_trace_count {d : Nat} {k : Int} (hk : 1≤k) (lo : k^2<(d:Int)) (hi : (d:Int)<(k+1)^2)
    (fund : d%4=2 ∨ d%4=3) (sf : SquarefreeNat d) (m : Int) (off : m^2≠4*(d:Int)^2)
    (xs : List (FormTriple × FormTriple)) (nd : xs.Nodup)
    (all : ∀ x ∈ xs, reducedTriple d x.1 ∧ reducedTriple d x.2 ∧ tripleTrace x.1 x.2=m) :
    xs.length≤2*divisorRootCount d (4*(d:Int)^2-m^2).natAbs*(134*((12*(3*k).toNat^4).log2+1))^2 := by
  classical
  by_cases empty : xs=[]
  · simp [empty]
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil xs empty
  obtain ⟨hf,hg,tr⟩ := all v hv
  have ns : ¬ ∃ z : Int, z^2=(d:Int) := by
    rintro ⟨z,hz⟩
    let a := (z.natAbs:Int)
    have l := Int.natAbs_eq z
    have h : a^2=(d:Int) := by rcases l with l|l <;> dsimp [a] <;> grind only
    have pos : 0≤a := by dsimp [a]; omega
    by_cases low : a≤k
    · have g := Int.mul_nonneg (by omega : 0≤k-a) (by omega : 0≤k+a); grind only
    · have g := Int.mul_nonneg (by omega : 0≤a-(k+1)) (by omega : 0≤a+(k+1)); grind only
  let D := 4*(d:Int)^2-m^2
  let ls := traceLabels d D.natAbs
  let bucket (u : Int × Int) := xs.filter fun x =>
    decide (LatticeLabel v.1 v.2 x.1 x.2 u.1 u.2 ∧ u.1≠0)
  have cover : xs ⊆ ls.flatMap bucket := by
    intro x hx
    obtain ⟨a,b,mx⟩ := all x hx
    obtain ⟨t,z,tn,div,root,label⟩ := lattice_label_exists ns hf hg a b (tr.trans mx.symm)
    rw [tr] at div
    exact List.mem_flatMap.mpr ⟨(t,z),mem_traceLabels (by dsimp [D]; omega) div root,
      List.mem_filter.mpr ⟨hx,decide_eq_true ⟨label,tn⟩⟩⟩
  let B := (134*((12*(3*k).toNat^4).log2+1))^2
  have bound (u : Int × Int) : (bucket u).length≤B := by
    by_cases nil : bucket u=[]
    · simp [nil]
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil (bucket u) nil
    obtain ⟨my,ley⟩ := List.mem_filter.mp hy
    have ly := of_decide_eq_true ley
    obtain ⟨fy,gy,ty⟩ := all y my
    apply reduced_orbit_multiplicity hk lo hi fy gy (by change (tripleTrace y.1 y.2)^2≠_; rwa [ty])
      (bucket u) (nd.filter _)
    · intro x hx
      obtain ⟨l,r,_⟩ := all x (List.mem_filter.mp hx).1
      exact ⟨l,r⟩
    · intro x hx
      have lx := of_decide_eq_true (List.mem_filter.mp hx).2
      exact lattice_label_unique hf fund sf ly.2 ly.1 lx.1
  have pack (labels : List (Int × Int)) : (labels.flatMap bucket).length≤labels.length*B := by
    induction labels with
    | nil => simp
    | cons u us ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have h := bound u; omega
  have size := Nat.le_trans (nd.length_le_of_subset cover) (pack ls)
  simpa [ls,D,B,traceLabels_length] using size

#print axioms fixed_trace_count

private def divisorsUpTo (n : Nat) : List Nat := (List.range (n+1)).filter fun t => decide (t ∣ n)
private theorem divisors_mem {n t : Nat} (hn : 0<n) : t∈divisorsUpTo n ↔ t ∣ n := by
  simp only [divisorsUpTo,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨by have := Nat.le_of_dvd hn h; omega,h⟩⟩
private theorem divisors_nodup (n : Nat) : (divisorsUpTo n).Nodup := List.nodup_range.filter _

private def slotsOf (w : α → Nat) (xs : List α) : List (α × Nat) :=
  xs.flatMap fun x => (List.range (w x)).map (x,·)

private theorem weights_subset (w : α → Nat) {xs ys : List α} (nd : xs.Nodup) (sub : xs⊆ys) :
    (xs.map w).sum≤(ys.map w).sum := by
  have eq (l : List α) : (slotsOf w l).length=(l.map w).sum := by simp [slotsOf,List.length_flatMap]
  rw [←eq,←eq]
  have distinct : (slotsOf w xs).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _; apply List.pairwise_map.mpr
      exact List.nodup_range.imp fun ne h => ne (congrArg Prod.snd h)
    · apply nd.imp
      intro a b ne x hx y hy h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Prod.fst h)
  apply distinct.length_le_of_subset
  intro x hx
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hx
  exact List.mem_flatMap.mpr ⟨a,sub ha,h⟩

private theorem weights_add_bound {w : α → Nat} {xs : List α} {B : Nat} (h : ∀ x∈xs, w x≤B) :
    (xs.map w).sum≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega

private theorem weights_product (w : Nat → Nat) (xs ys : List Nat)
    (factor : ∀ a∈xs, ∀ b∈ys, w (a*b)=w a*w b) :
    (((xs.flatMap fun a => ys.map fun b => a*b).map w).sum)=(xs.map w).sum*(ys.map w).sum := by
  have row (a : Nat) (l : List Nat) (ok : ∀ b∈l, w (a*b)=w a*w b) :
      ((l.map (fun b => a*b)).map w).sum=w a*(l.map w).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      rw [ok x List.mem_cons_self,ih (fun b hb => ok b (List.mem_cons_of_mem _ hb))]
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.add_mul]
    rw [row a ys (factor a List.mem_cons_self),ih (fun b hb => factor b (List.mem_cons_of_mem _ hb))]

private theorem divisor_count_product {d : Int} {m n : Nat} (hm : 0<m) (hn : 0<n) (cop : m.gcd n=1) :
    divisorRootCount d (m*n)≤divisorRootCount d m*divisorRootCount d n := by
  let w (a : Nat) := (localRoots d a).length
  let u := divisorsUpTo m; let v := divisorsUpTo n
  let ws := u.flatMap fun a => v.map fun b => a*b
  have sub : divisorsUpTo (m*n)⊆ws := by
    intro t ht
    obtain ⟨a,b,ha,hb,eq⟩ := Nat.dvd_mul.mp ((divisors_mem (Nat.mul_pos hm hn)).mp ht)
    exact List.mem_flatMap.mpr ⟨a,(divisors_mem hm).mpr ha,List.mem_map.mpr ⟨b,(divisors_mem hn).mpr hb,eq⟩⟩
  have le := weights_subset w (divisors_nodup _) sub
  have eq := weights_product w u v (by
    intro a ha b hb
    have a' := (divisors_mem hm).mp ha; have b' := (divisors_mem hn).mp hb
    have ab : a.gcd b=1 := Nat.gcd_eq_one_iff.mpr fun t l r => Nat.gcd_eq_one_iff.mp cop t (Nat.dvd_trans l a') (Nat.dvd_trans r b')
    have ap := Nat.pos_of_dvd_of_pos a' hm; have bp := Nat.pos_of_dvd_of_pos b' hn
    simpa [w,Int.natCast_mul] using localRoots_multiplicative d a b ap bp ab)
  change _≤(u.map w).sum*(v.map w).sum
  rw [←eq]; exact le

private theorem prime_divisors_only {p a : Nat} (hp : Prime (p:Int)) (h : a ∣ p) : a=1 ∨ a=p := by
  have pp := hp.1
  obtain ⟨v,hv⟩ := h
  have av : 0<a ∧ 0<v := ⟨Nat.pos_of_mul_pos_right (by omega : 0<a*v),Nat.pos_of_mul_pos_left (by omega : 0<a*v)⟩
  by_cases a1 : a=1
  · exact Or.inl a1
  by_cases v1 : v=1
  · right; simpa [v1] using hv.symm
  have e := congrArg (fun n : Nat => (n:Int)) hv
  exact False.elim (hp.2 ⟨a,v,by omega,by omega,by simpa [Int.natCast_mul] using e⟩)

private theorem divisors_at_power {p t : Nat} (hp : Prime (p:Int)) (a : Nat) (div : t ∣ p^a) :
    ∃ i : Nat, i≤a ∧ t=p^i := by
  induction a generalizing t with
  | zero =>
    have e : t ∣ 1 := by simpa using div
    exact ⟨0,Nat.zero_le _,by simpa using Nat.eq_one_of_dvd_one e⟩
  | succ a ih =>
    rw [Nat.pow_succ] at div
    obtain ⟨u,v,lu,lv,h⟩ := Nat.dvd_mul.mp div
    obtain ⟨i,hi,eq⟩ := ih lu
    rcases prime_divisors_only hp lv with v1|vp
    · exact ⟨i,by omega,by simpa [v1,eq] using h.symm⟩
    · exact ⟨i+1,by omega,by simpa [vp,eq,Nat.pow_succ] using h.symm⟩

private theorem prime_power_count_le {d p : Nat} (sf : SquarefreeNat d) (fund : d%4=2 ∨ d%4=3)
    (hp : Prime (p:Int)) (a : Nat) : divisorRootCount d (p^a)≤2*(a+1) := by
  classical
  let w (t : Nat) := (localRoots d t).length
  let ls := (List.range (a+1)).map fun i => p^i
  have pp := hp.1
  have sub : divisorsUpTo (p^a)⊆ls := by
    intro t h
    obtain ⟨i,l,e⟩ := divisors_at_power hp a ((divisors_mem (Nat.pow_pos (by omega))).mp h)
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),e.symm⟩
  have bound : ∀ t∈ls, w t≤2 := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    cases i with
    | zero => simp [w,localRoots]
    | succ i =>
      have h := prime_power_root_coefficient sf fund p hp i
      have sign : splittingSign d p=0 ∨ splittingSign d p=1 ∨ splittingSign d p= -1 := by
        unfold splittingSign; split
        · exact Or.inl rfl
        · split <;> simp
      simp only [w,Int.natCast_pow]
      have coeff : (splittingSign d p)^i*(1+splittingSign d p)≤2 := by
        rcases sign with s|s|s <;> rw [s]
        · cases i <;> simp [Int.pow_succ] <;> decide
        · simp [Int.one_pow]
        · simp
      rw [←h] at coeff
      omega
  exact Nat.le_trans (weights_subset w (divisors_nodup _) sub)
    (by simpa [ls,Nat.mul_comm] using weights_add_bound bound)

private theorem prime_divisor_of_large (n : Nat) (large : 1<n) :
    ∃ p : Nat, Prime (p:Int) ∧ p ∣ n := by
  classical
  by_cases hp : Prime (n:Int)
  · exact ⟨n,hp,Nat.dvd_refl _⟩
  have comp : Composite (n:Int) := Classical.byContradiction (fun no => hp ⟨by omega,no⟩)
  obtain ⟨a,b,al,bl,h⟩ := comp
  let A := a.toNat; let B := b.toNat
  have eq : n=A*B := by dsimp [A,B]; rw [←Int.toNat_mul (by omega) (by omega),←h]; simp
  have lt : A<n := by
    have h := Nat.mul_lt_mul_of_pos_left (by dsimp [B]; omega : 1<B) (by dsimp [A]; omega : 0<A)
    omega
  obtain ⟨p,pp,pd⟩ := prime_divisor_of_large A (by dsimp [A]; omega)
  exact ⟨p,pp,Nat.dvd_trans pd ⟨B,eq⟩⟩
termination_by n

private theorem strip_prime_factor {p : Nat} (pp : 1<p) (n : Nat) (nn : 0<n) :
    ∃ a v : Nat, n=p^a*v ∧ 0<v ∧ ¬p ∣ v := by
  by_cases div : p ∣ n
  · obtain ⟨w,ew⟩ := div
    have wp := Nat.pos_of_mul_pos_left (by omega : 0<p*w)
    have lt := Nat.mul_lt_mul_of_pos_right pp wp
    have small : w<n := by omega
    obtain ⟨a,v,eq,pos,un⟩ := strip_prime_factor pp w wp
    exact ⟨a+1,v,by rw [ew,eq,Nat.pow_succ]; grind only,pos,un⟩
  · exact ⟨0,n,by simp,nn,div⟩
termination_by n

private def smallFactors (b n : Nat) := (List.range (b+1)).filter fun t => decide (t ∣ n)
private theorem smallFactors_mono {b u v : Nat} (div : u ∣ v) : smallFactors b u⊆smallFactors b v := by
  intro t ht
  obtain ⟨l,r⟩ := List.mem_filter.mp ht
  exact List.mem_filter.mpr ⟨l,decide_eq_true (Nat.dvd_trans (of_decide_eq_true r) div)⟩

private theorem smallFactors_drop {b p u n : Nat} (small : p≤b) (div : u ∣ n) (pn : p ∣ n) (un : ¬p ∣ u) :
    (smallFactors b u).length+1≤(smallFactors b n).length := by
  have nd : (p::smallFactors b u).Nodup := List.nodup_cons.mpr ⟨fun h => un (of_decide_eq_true (List.mem_filter.mp h).2),
    List.nodup_range.filter _⟩
  apply nd.length_le_of_subset
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true pn⟩
  · exact smallFactors_mono div h

private theorem simple_power_majorant (a : Nat) (ha : 0<a) : 2*(a+1)≤4^a := by
  cases a with
  | zero => omega
  | succ a =>
    induction a with
    | zero => decide
    | succ a ih => rw [Nat.pow_succ 4 (a+1)]; omega

private theorem power_envelope (m : Nat) (hm : 1≤m) : ∃ C : Nat, 1≤C ∧
    ∀ a : Nat, (2*(a+1))^m≤C*2^a := by
  obtain ⟨K,bound⟩ := absorb_log_factor m hm
  let C := (2*(K+1))^m
  have cp : 0<C := Nat.pow_pos (by omega)
  refine ⟨C,cp,fun a => ?_⟩
  by_cases high : K≤2^a
  · have h := bound (2^a) high
    rw [Nat.log2_two_pow] at h
    have l := Nat.pow_le_pow_left (by omega : 2*(a+1)≤128*(a+3)) m
    exact Nat.le_trans (Nat.le_trans l h) (by have := Nat.mul_le_mul_right (2^a) cp; omega)
  · have ap := Nat.lt_pow_self (a := 2) (n := a) (by decide)
    have l := Nat.pow_le_pow_left (by omega : 2*(a+1)≤2*(K+1)) m
    exact Nat.le_trans l (by change C≤_; have := Nat.mul_le_mul_left C (Nat.pow_pos (n := a) (by decide : 0<2)); omega)

private theorem divisor_size_aux {d : Nat} (sf : SquarefreeNat d) (fund : d%4=2 ∨ d%4=3)
    {m C : Nat} (cp : 1≤C) (env : ∀ a : Nat, (2*(a+1))^m≤C*2^a) (n : Nat) (nn : 0<n) :
    (divisorRootCount d n)^m ≤ C^(smallFactors (4^m) n).length*n := by
  by_cases one : n=1
  · subst n
    have e : divisorRootCount d 1=1 := by simp [divisorRootCount,localRoots,List.range_succ]
    rw [e,Nat.one_pow,Nat.mul_one]; exact Nat.pow_pos cp
  obtain ⟨p,pp,pn⟩ := prime_divisor_of_large n (by omega)
  have hp : 1<p := by have := pp.1; omega
  obtain ⟨a,v,eq,vp,un⟩ := strip_prime_factor hp n nn
  have apos : 0<a := by
    by_cases z : a=0
    · subst a; simp only [Nat.pow_zero,Nat.one_mul] at eq
      exact False.elim (un (eq ▸ pn))
    · omega
  have pbig : 1<p^a := Nat.one_lt_pow (by omega) hp
  have vs : v<n := by
    have := Nat.mul_lt_mul_of_pos_right pbig vp
    omega
  have cop : p.gcd v=1 := Nat.gcd_eq_one_iff.mpr (fun t dt dv => by
    rcases prime_divisors_only pp dt with h|rfl; exact h; exact False.elim (un dv))
  have bound := divisor_count_product (d := (d:Int)) (Nat.pow_pos (n := a) (by omega : 0<p)) vp (Nat.gcd_pow_left_of_gcd_eq_one cop)
  have loc := prime_power_count_le sf fund pp a
  have ih := divisor_size_aux sf fund cp env v vp
  let i := (smallFactors (4^m) v).length
  let j := (smallFactors (4^m) n).length
  have vn : v ∣ n := ⟨p^a,by grind only⟩
  have last : (2*(a+1))^m*C^i≤C^j*p^a := by
    by_cases small : p≤4^m
    · have drop : i+1≤j := smallFactors_drop small vn pn un
      have h := Nat.pow_le_pow_right cp drop
      have pl := Nat.pow_le_pow_left (show 2≤p by omega) a
      calc (2*(a+1))^m*C^i ≤ (C*2^a)*C^i := Nat.mul_le_mul_right _ (env a)
           _ = C^(i+1)*2^a := by rw [Nat.pow_succ]; grind only
           _ ≤ C^j*p^a := Nat.mul_le_mul h pl
    · have le : i≤j := (show (smallFactors (4^m) v).Nodup from List.nodup_range.filter _).length_le_of_subset (smallFactors_mono vn)
      have h := Nat.pow_le_pow_right cp le
      have r : (2*(a+1))^m≤p^a := by
        calc (2*(a+1))^m≤(4^a)^m := Nat.pow_le_pow_left (simple_power_majorant a apos) m
             _ = (4^m)^a := by rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm a m]
             _ ≤ p^a := Nat.pow_le_pow_left (by omega) _
      rw [Nat.mul_comm (C^j)]; exact Nat.mul_le_mul r h
  calc (divisorRootCount d n)^m ≤ (divisorRootCount d (p^a)*divisorRootCount d v)^m := by
         apply Nat.pow_le_pow_left; rwa [eq]
       _ ≤ (2*(a+1))^m*(C^i*v) := by rw [Nat.mul_pow]; exact Nat.mul_le_mul (Nat.pow_le_pow_left loc _) ih
       _ = ((2*(a+1))^m*C^i)*v := by rw [Nat.mul_assoc]
       _ ≤ (C^j*p^a)*v := Nat.mul_le_mul_right _ last
       _ = _ := by change (C^j*p^a)*v=C^j*n; rw [Nat.mul_assoc,←eq]
termination_by n

/-- Uniform subpower bound for the number of signed-root labels apart
from the sign. The constant depends on m alone, not the discriminant. -/
theorem divisor_root_subpower (m : Nat) (hm : 1≤m) : ∃ B : Nat, ∀ d n : Nat,
    SquarefreeNat d → (d%4=2 ∨ d%4=3) → 0<n → (divisorRootCount d n)^m≤B*n := by
  obtain ⟨C,cp,env⟩ := power_envelope m hm
  refine ⟨C^(4^m+1),fun d n sf fund nn => ?_⟩
  have small : (smallFactors (4^m) n).length≤4^m+1 := by
    simpa only [smallFactors,List.length_range] using (List.length_filter_le (p := fun t : Nat => decide (t ∣ n)) (l := List.range (4^m+1)))
  exact Nat.le_trans (divisor_size_aux sf fund cp env n nn) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right cp small))

#print axioms divisor_root_subpower

/-- In the entire near-diagonal trace range, the multiplicity at one
nondegenerate trace grows more slowly than every fixed positive power. -/
theorem fixed_trace_subpower (e : Nat) (ep : 1≤e) : ∃ D : Nat, ∀ d k : Nat, D≤d → 1≤k →
    (k:Int)^2<d → (d:Int)<((k:Int)+1)^2 → (d%4=2 ∨ d%4=3) → SquarefreeNat d →
    ∀ m : Int, m.natAbs≤3*d → m^2≠4*(d:Int)^2 → ∀ xs : List (FormTriple × FormTriple), xs.Nodup →
    (∀ x∈xs, reducedTriple d x.1 ∧ reducedTriple d x.2 ∧ tripleTrace x.1 x.2=m) → xs.length^e≤d := by
  obtain ⟨B,bound⟩ := divisor_root_subpower (8*e) (by omega)
  obtain ⟨K,absorb⟩ := absorb_log_factor (10*e) (by omega)
  refine ⟨max 1024 (max K B),fun d k large kp lo hi fund sf m near off xs nd all => ?_⟩
  have dp : 0<d := by omega
  let n := (4*(d:Int)^2-m^2).natAbs
  have npos : 0<n := Int.natAbs_pos.mpr (by omega)
  have nbound : n≤d^3 := by
    have h := Int.natAbs_sub_le (4*(d:Int)^2) (m^2)
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h
    have q := Nat.pow_le_pow_left near 2
    have c := Nat.mul_le_mul_right (d^2) (by omega : 13≤d)
    change n≤_; dsimp [n]; change (4*(d:Int)^2-m^2).natAbs ≤ d^3
    change _ ≤ 4*d^2+m.natAbs^2 at h
    grind only
  let J := divisorRootCount d n
  have jb : J^(2*e)≤d := by
    have h := bound d n sf fund npos
    have b : B*n≤d^4 := by
      calc B*n≤d*d^3 := Nat.mul_le_mul (by omega) nbound
           _ = d^4 := by grind only
    have big : J^((2*e)*4)≤d^4 := by
      rw [show (2*e)*4=8*e by omega]; exact Nat.le_trans h b
    rw [Nat.pow_mul] at big
    by_cases g : J^(2*e)≤d
    · exact g
    · have := Nat.pow_lt_pow_left (by omega : d<J^(2*e)) (by decide : 4≠0); omega
  let H := 12*(3*k)^4
  let G := 134*(H.log2+1)
  let L := 128*(d.log2+3)
  have kk : k^2≤d := by have h := lo; rw [←Int.natCast_pow] at h; omega
  have Hcap : H≤d^3 := by
    have l := Nat.pow_le_pow_left kk 2
    have c := Nat.mul_le_mul_right (d^2) (by omega : 972≤d)
    dsimp [H]; grind only
  have lg : H.log2<3*(d.log2+1) := by
    apply (Nat.log2_lt (by dsimp [H]; exact Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))))).mpr
    have r := Nat.pow_lt_pow_left (Nat.lt_log2_self (n := d)) (by decide : 3≠0)
    rw [←Nat.pow_mul] at r
    rw [Nat.mul_comm 3]; exact Nat.lt_of_le_of_lt Hcap r
  have logbound : 2*G^2≤L^5 := by
    have l : G≤L^2 := by
      dsimp [G,L]
      have h := Nat.mul_le_mul (by omega : 1≤d.log2+3) (Nat.le_refl (d.log2+3))
      grind only
    have ll := Nat.pow_le_pow_left l 2
    have mul := Nat.mul_le_mul (by dsimp [L]; omega : 2≤L) ll
    grind only
  have gb : (2*G^2)^(2*e)≤d := by
    have h := Nat.pow_le_pow_left logbound (2*e)
    have eq : (L^5)^(2*e)=L^(10*e) := by rw [←Nat.pow_mul]; congr 1; omega
    rw [eq] at h
    exact Nat.le_trans h (absorb d (by omega))
  have count := fixed_trace_count (d := d) (k := (k:Int)) (by omega) lo hi fund sf m off xs nd all
  have ct : xs.length≤J*(2*G^2) := by
    have h : (3*(k:Int)).toNat=3*k := by omega
    rw [h] at count
    dsimp [J,n,G,H]; grind only
  have l := Nat.pow_le_pow_left ct (2*e)
  rw [Nat.mul_pow] at l
  have cap := Nat.le_trans l (Nat.mul_le_mul jb gb)
  by_cases small : xs.length^e≤d
  · exact small
  · have bad := Nat.pow_lt_pow_left (by omega : d<xs.length^e) (by decide : 2≠0)
    rw [←Nat.pow_mul,Nat.mul_comm e] at bad
    grind only

#print axioms fixed_trace_subpower

def coefficientsClose (H : Nat) (f g : FormTriple) : Prop :=
  (f.1-g.1).natAbs≤H ∧ (f.2.1-g.2.1).natAbs≤H ∧ (f.2.2-g.2.2).natAbs≤H

/-- A finite partition into sets of diameter H in the coefficient coordinates. -/
structure CoefficientBoxes (d H : Nat) (bs : List (List FormTriple)) : Prop where
  size : bs.flatten.length=reducedCount d
  nodup : bs.flatten.Nodup
  reduced : ∀ f ∈ bs.flatten, reducedTriple d f
  close : ∀ b ∈ bs, ∀ f ∈ b, ∀ g ∈ b, coefficientsClose H f g

private def collisionPairs (bs : List (List FormTriple)) :=
  bs.flatMap fun b => cartRows b b

private theorem collisions_nd {bs : List (List FormTriple)} (nd : bs.flatten.Nodup) :
    (collisionPairs bs).Nodup := by
  obtain ⟨single,cross⟩ := List.pairwise_flatten.mp nd
  apply List.pairwise_flatMap.mpr
  refine ⟨fun b hb => cart_nodup (single b hb) (single b hb),?_⟩
  apply cross.imp
  intro b c diff x hx y hy eq
  obtain ⟨x₁,x₂⟩ := x; obtain ⟨y₁,y₂⟩ := y
  exact diff x₁ (cart_mem.mp hx).1 y₁ (cart_mem.mp hy).1 (congrArg Prod.fst eq)

private theorem collisions_cauchy (bs : List (List FormTriple)) :
    bs.flatten.length^2≤bs.length*(collisionPairs bs).length := by
  let sizes (a : List (List FormTriple)) := a.map fun b => (b.length:Int)
  have sum (a : List (List FormTriple)) : (sizes a).sum=(a.flatten.length:Int) := by
    induction a with
    | nil => simp [sizes]
    | cons b a ih => simpa only [sizes,List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,Int.natCast_add] using (congrArg (fun t : Int => b.length+t) ih)
  have sq (a : List (List FormTriple)) : squareSum (sizes a)=((collisionPairs a).length:Int) := by
    induction a with
    | nil => rfl
    | cons b a ih =>
      change (b.length:Int)^2 + squareSum (sizes a)=_
      rw [ih]
      simp [collisionPairs,cart_len,List.length_flatMap] <;> grind only
  have h := box_collision_bound (sizes bs) _ _ (sum bs)
    (Int.le_refl (squareSum (sizes bs)-(bs.flatten.length:Int)))
  rw [sq] at h
  simp only [sizes,List.length_map] at h
  apply Int.ofNat_le.mp
  simp only [Int.natCast_pow,Int.natCast_mul]
  simpa only [show (bs.flatten.length:Int)+((collisionPairs bs).length-bs.flatten.length)=(collisionPairs bs).length by omega] using h

private theorem max_of_power_bounds {α : Type} (w : α → Nat) (xs : List α) {e d : Nat}
    (ep : 0<e) (bound : ∀ x∈xs, (w x)^e≤d) : ∃ W : Nat, W^e≤d ∧ ∀ x∈xs, w x≤W := by
  induction xs with
  | nil => exact ⟨0,by simp [Nat.zero_pow ep],by simp⟩
  | cons x xs ih =>
    obtain ⟨v,vb,vs⟩ := ih (fun a h => bound a (List.mem_cons_of_mem _ h))
    have wb := bound x List.mem_cons_self
    refine ⟨max (w x) v,?_,?_⟩
    · cases Nat.le_total (w x) v with
      | inl h => simpa [Nat.max_eq_right h] using vb
      | inr h => simpa [Nat.max_eq_left h] using wb
    · intro a ha; rcases List.mem_cons.mp ha with rfl|h
      · exact Nat.le_max_left .. 
      · exact Nat.le_trans (vs a h) (Nat.le_max_right ..)

private theorem natabs_interval {x : Int} {H : Nat} (h : x.natAbs≤H) : -(H:Int)≤x ∧ x≤H := by
  rcases Int.natAbs_eq x with p|p <;> omega

/-- A fixed coefficient cover gives a second-moment inequality. All
arithmetic estimates on off-diagonal pairs have been discharged. -/
theorem coefficient_box_second_moment (e : Nat) (ep : 1≤e) : ∃ D : Nat, ∀ d k H : Nat,
    D≤d → 1≤k → (k:Int)^2<d → (d:Int)<((k:Int)+1)^2 →
    (d%4=2 ∨ d%4=3) → SquarefreeNat d → H^2≤d → ∀ bs, CoefficientBoxes d H bs →
    ∃ W : Nat, W^e≤d ∧ (reducedCount d)^2≤bs.length*(reducedCount d+(3*H^2+1)*W) := by
  classical
  obtain ⟨D,bound⟩ := fixed_trace_subpower e ep
  refine ⟨max D 1,fun d k H large kp lo hi fund sf cap bs box => ?_⟩
  let pairs := collisionPairs bs
  let trace (x : FormTriple × FormTriple) := tripleTrace x.1 x.2
  let fiber (m : Int) := pairs.filter fun x => decide (trace x=m ∧ x.1≠x.2)
  let bottom := 2*(d:Int)-2*(H:Int)^2
  let labels := (List.range (3*H^2+1)).map fun i : Nat => bottom+i
  have hc : (H:Int)^2≤d := by simpa using Int.ofNat_le.mpr cap
  have ns : ¬∃ z : Int, z^2=(d:Int) := fun ⟨z,h⟩ => nonsquare_between (by omega) lo hi h
  have props {x : FormTriple × FormTriple} (h : x ∈ pairs) :
      reducedTriple d x.1 ∧ reducedTriple d x.2 ∧ bottom≤trace x ∧ trace x≤2*(d:Int)+(H:Int)^2 := by
    obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp h
    rcases x with ⟨f,g⟩
    obtain ⟨l,r⟩ := cart_mem.mp hx
    have f' := box.reduced _ (List.mem_flatten_of_mem hb l)
    have g' := box.reduced _ (List.mem_flatten_of_mem hb r)
    obtain ⟨a,p,q⟩ := box.close b hb f l g r
    have z := close_pair_trace f'.1 g'.1 (natabs_interval a) (natabs_interval p) (natabs_interval q)
    dsimp [bottom,trace,tripleTrace]
    exact ⟨f',g',by omega,by omega⟩
  have nd := collisions_nd box.nodup
  have localBound (m : Int) : (fiber m).length^e≤d := by
    by_cases empty : fiber m=[]
    · simp [empty,Nat.zero_pow ep]
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ empty
    obtain ⟨inPairs,eqne⟩ := List.mem_filter.mp hx
    obtain ⟨eq,ne⟩ := of_decide_eq_true eqne
    obtain ⟨f,g,l,r⟩ := props inPairs
    have l0 : 0≤m := by dsimp [bottom] at l; omega
    have mabs : m.natAbs≤3*d := by have := Int.natAbs_of_nonneg l0; omega
    have off : m^2≠4*(d:Int)^2 := by
      intro bad
      have p : (m-2*(d:Int))*(m+2*(d:Int))=0 := by grind only
      have eq' : m=2*(d:Int) := by rcases Int.mul_eq_zero.mp p with z|z <;> omega
      obtain ⟨a,b,c⟩ := pair_trace_diagonal f.1 g.1 f.2.1 ns (eq.trans eq')
      exact ne (Prod.ext a (Prod.ext b c))
    apply bound d k (by omega) kp lo hi fund sf m mabs off (fiber m) (nd.filter _)
    intro x hx
    obtain ⟨p,filt⟩ := List.mem_filter.mp hx
    have h := props p
    exact ⟨h.1,h.2.1,(of_decide_eq_true filt).1⟩
  obtain ⟨W,wb,wmax⟩ := max_of_power_bounds (fun m => (fiber m).length) labels ep (fun m _ => localBound m)
  let diag := bs.flatten.map fun x => (x,x)
  have sub : pairs⊆diag++labels.flatMap fiber := by
    rintro ⟨f,g⟩ hx
    by_cases same : f=g
    · subst g; apply List.mem_append_left
      obtain ⟨b,hb,r⟩ := List.mem_flatMap.mp hx
      exact List.mem_map.mpr ⟨f,List.mem_flatten_of_mem hb (cart_mem.mp r).1,rfl⟩
    · let m := trace (f,g)
      have ⟨_,_,l,r⟩ := props hx
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨m,List.mem_map.mpr ⟨(m-bottom).toNat,List.mem_range.mpr ?_,?_⟩,
        List.mem_filter.mpr ⟨hx,decide_eq_true ⟨rfl,same⟩⟩⟩
      · dsimp [bottom,m] at *; have p : ((H^2:Nat):Int)=(H:Int)^2 := by simp
        omega
      · dsimp [m]; omega
  have len := nd.length_le_of_subset sub
  have off := weights_add_bound (w := fun m => (fiber m).length) wmax
  simp only [diag,List.length_append,List.length_map,List.length_flatMap] at len
  have labelLen : labels.length=3*H^2+1 := by simp [labels]
  rw [labelLen] at off
  have sq := collisions_cauchy bs
  rw [box.size] at sq len
  exact ⟨W,wb,Nat.le_trans sq (Nat.mul_le_mul_left _ (by omega))⟩


/-- The remaining geometric input. The number of boxes saves a fixed power
and their coefficient diameters are O(d^(1/4)), with uniform constants. -/
private def CoverAt (h : Nat) : Prop := ∃ C D : Nat, ∀ d : Nat, D≤d →
  SquarefreeNat d → (d%4=2 ∨ d%4=3) → ¬TwoOnes d →
  ∃ H : Nat, ∃ bs : List (List FormTriple), 1≤H ∧ H^4≤C*d ∧
    bs.length^(2*h)≤d^(h-1) ∧ CoefficientBoxes d H bs

def MissedCoefficientCover : Prop := ∃ h : Nat, 2≤h ∧ CoverAt h

private theorem missed_at_of_cover {h : Nat} (hp : 2≤h) (cover : CoverAt h) : MissedAt (8*h) := by
  obtain ⟨C,D,geom⟩ := cover
  let q := 8*h
  have qp : 1≤q := by dsimp [q]; omega
  obtain ⟨E,est⟩ := coefficient_box_second_moment q qp
  refine ⟨max (max (max D E) (max 4 C)) (max ((16*C)^(4*h)) (2^(2*q))),?_⟩
  intro d large sf fund miss
  obtain ⟨H,bs,Hp,H4,Bpow,box⟩ := geom d (by omega) sf fund miss
  let k := d.sqrt
  have ku : d<(k+1)^2 := by simpa [k,Nat.pow_two] using Nat.lt_succ_sqrt d
  have kl : k^2<d := by
    have l : k^2≤d := by simpa [k,Nat.pow_two] using Nat.sqrt_le d
    have s := sq_mod_four (k:Int)
    have eq : ((k^2:Nat):Int)=(k:Int)^2 := by simp
    omega
  have kp : 1≤k := by
    by_cases pos : k=0
    · rw [pos] at ku; simp at ku; omega
    · omega
  have cap : H^2≤d := by
    have b := Nat.mul_le_mul_right d (by omega : C≤d)
    by_cases g : H^2≤d
    · exact g
    · have big := Nat.pow_lt_pow_left (by omega : d<H^2) (by decide : 2≠0)
      rw [←Nat.pow_mul] at big; grind only
  obtain ⟨W,wb,moment⟩ := est d k H (by omega) kp (by simpa using Int.ofNat_lt.mpr kl)
    (by simpa using Int.ofNat_lt.mpr ku) fund sf cap bs box
  let B := bs.length
  let R := reducedCount d
  let U := (3*H^2+1)*W
  change R^2≤B*(R+U) at moment
  have dp : 1≤d := by omega
  have Bq : B^q≤d^(4*(h-1)) := by
    have p := Nat.pow_le_pow_left Bpow 4
    rw [←Nat.pow_mul,←Nat.pow_mul] at p
    simpa only [show 2*h*4=q by dsimp [q]; omega,Nat.mul_comm (h-1) 4] using p
  have Uq : U^q≤d^(4*h+2) := by
    have hsq : 1≤H^2 := Nat.pow_pos Hp
    have init := Nat.pow_le_pow_left (by omega : 3*H^2+1≤4*H^2) 2
    have hc : (3*H^2+1)^2≤(16*C)*d := by
      have := Nat.mul_le_mul_left 16 H4; grind only
    have he := Nat.pow_le_pow_left hc (4*h)
    rw [←Nat.pow_mul,Nat.mul_pow] at he
    change ((3*H^2+1)*W)^q≤_
    rw [Nat.mul_pow]
    have e : 2*(4*h)=q := by dsimp [q]; omega
    rw [e] at he
    have coef := Nat.mul_le_mul_right (d^(4*h)) (by omega : (16*C)^(4*h)≤d)
    calc (3*H^2+1)^q*W^q ≤ (d*d^(4*h))*d := Nat.mul_le_mul (Nat.le_trans he coef) wb
         _ = d^(4*h+2) := by rw [Nat.pow_succ,Nat.pow_succ]; grind only
  have twoBig : 2^(2*q)≤d := by omega
  by_cases small : R≤U
  · have g := Nat.mul_le_mul_left B (show R+U≤2*U by omega)
    have base : R^2≤2*B*U := by grind only
    have p := Nat.pow_le_pow_left base q
    rw [←Nat.pow_mul,Nat.mul_pow,Nat.mul_pow] at p
    have two := Nat.le_trans (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : q≤2*q)) twoBig
    calc R^(2*q)≤(2^q*B^q)*U^q := p
         _ ≤ (d*d^(4*(h-1)))*d^(4*h+2) := Nat.mul_le_mul (Nat.mul_le_mul two Bq) Uq
         _ = d^(q-1) := by rw [←Nat.pow_succ',←Nat.pow_add]; congr 1; dsimp [q]; omega
  · have rp : 0<R := by omega
    have g := Nat.mul_le_mul_left B (show R+U≤2*R by omega)
    have base : R≤2*B := Nat.le_of_mul_le_mul_right (by grind only : R*R≤2*B*R) rp
    have capB : B^(2*q)≤d^(8*(h-1)) := by
      have p := Nat.pow_le_pow_left Bq 2
      rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm q 2] at p
      simpa only [show 4*(h-1)*2=8*(h-1) by omega] using p
    calc R^(2*q) ≤ (2*B)^(2*q) := Nat.pow_le_pow_left base _
         _ = 2^(2*q)*B^(2*q) := Nat.mul_pow ..
         _ ≤ d*d^(8*(h-1)) := Nat.mul_le_mul twoBig capB
         _ ≤ d^(q-1) := by rw [←Nat.pow_succ']; apply Nat.pow_le_pow_right dp; dsimp [q]; omega

theorem missed_upper_of_coefficient_cover (cover : MissedCoefficientCover) : MissedSizeUpper := by
  obtain ⟨h,hp,geom⟩ := cover
  obtain ⟨D,bound⟩ := missed_at_of_cover hp geom
  exact ⟨8*h,D,by omega,bound⟩

theorem statement_of_root_density_and_cover (density : RootDensityLower) (cover : MissedCoefficientCover) :
    Statement := statement_of_root_density_and_missed_bound density (missed_upper_of_coefficient_cover cover)

#print axioms coefficient_box_second_moment
#print axioms missed_upper_of_coefficient_cover
#print axioms statement_of_root_density_and_cover
/-- Rational coordinates of a reduced form at the integer part k of √d. -/
def projectedRoot (k : Int) (f : FormTriple) := (f.1:Rat)/((k:Rat)+(f.2.1:Rat))

def addDigit (h x : Rat) := 1/(h+x)
def wordValue : List Nat → Rat → Rat
  | [], x => x
  | h::w, x => addDigit h (wordValue w x)

/-- Digits occur in pairs. A pair 11 in the two designated positions is forbidden. -/
inductive PairedWord (M : Nat) : Nat → List Nat → Prop where
  | nil : PairedWord M 0 []
  | cons {a b m w} : 1≤a → a≤M → 1≤b → b≤M → (a≠1 ∨ b≠1) → PairedWord M m w →
      PairedWord M (m+1) (a::b::w)

private def UnitRat (x : Rat) := 0≤x ∧ x≤1
private theorem addDigit_unit {h x : Rat} (hp : 1≤h) (hx : 0≤x) : UnitRat (addDigit h x) := by
  have pos : 0<h+x := by grind
  have eq := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt pos)
  change 0≤1/(h+x) ∧ 1/(h+x)≤1
  constructor <;> apply Rat.le_of_mul_le_mul_right (c := h+x) _ pos <;> grind only

private theorem wordValue_unit {M m w} (ok : PairedWord M m w) {x : Rat} (hx : UnitRat x) :
    UnitRat (wordValue w x) := by
  induction ok with
  | nil => exact hx
  | cons ha _ hb _ _ _ ih =>
    exact addDigit_unit (Rat.natCast_le_natCast.mpr ha) (addDigit_unit (Rat.natCast_le_natCast.mpr hb) ih.1).1

private theorem addDigit_error {h u v k E : Rat} (hp : 1≤h) (hu : 0≤u) (hv : 0≤v)
    (err : -E≤k*(u-v) ∧ k*(u-v)≤E) :
    -E≤k*(addDigit h u-addDigit h v) ∧ k*(addDigit h u-addDigit h v)≤E := by
  let D := (h+u)*(h+v)
  have s := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt (by grind : 0<h+u))
  have t := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt (by grind : 0<h+v))
  have l := congrArg (fun a : Rat => a*(h+v)) s
  have r := congrArg (fun a : Rat => a*(h+u)) t
  have eq : (addDigit h u-addDigit h v)*D=v-u := by dsimp [D,addDigit] at *; grind only
  have pos : 1≤D := Rat.le_trans (by grind : 1≤1*(h+v)) (Rat.mul_le_mul_of_nonneg_right (by grind) (by grind))
  have mag : 0≤E := by grind only
  have x := Rat.mul_le_mul_of_nonneg_left pos mag
  have kin := congrArg (fun a : Rat => k*a) eq
  constructor <;> apply Rat.le_of_mul_le_mul_right (c := D) _ (by grind) <;> grind only

private theorem projected_bounds {d k : Int} {f : FormTriple} (hk : 1≤k) (lo : k^2<d) (hi : d<(k+1)^2)
    (red : reducedTriple d f) : UnitRat (projectedRoot k f) := by
  rcases f with ⟨A,P,Q⟩
  change CFReduced d A P Q at red
  obtain ⟨h,eq,hh,_,_,_⟩ := digit_exists (by omega) lo hi red
  have ⟨_,a,_,l,r⟩ := red
  have low := (Int.le_ediv_iff_mul_le a).mp (eq ▸ hh)
  have ap : 0<(A:Rat) := Rat.intCast_lt_intCast.mpr a
  have sum : (A:Rat)≤(k:Rat)+(P:Rat) := by
    rw [←Rat.intCast_add]; exact Rat.intCast_le_intCast.mpr (by omega)
  have pos : 0<(k:Rat)+(P:Rat) := by grind
  change 0≤(A:Rat)/((k:Rat)+(P:Rat)) ∧ (A:Rat)/((k:Rat)+(P:Rat))≤1
  have e := Rat.div_mul_cancel (a := (A:Rat)) (Rat.ne_of_gt pos)
  constructor <;> apply Rat.le_of_mul_le_mul_right (c := (k:Rat)+(P:Rat)) _ pos <;> grind only

private def nextForm (f : FormTriple) (h : Int) : FormTriple :=
  (f.2.2+2*h*f.2.1-h^2*f.1,h*f.1-f.2.1,f.1)

private theorem rational_step_error {K A P A' P' h d : Rat} (kp : 1≤K) (p : 0≤P) (p' : 0≤P')
    (a' : 0<A') (h1 : 1≤h) (dlo : K^2≤d) (dhi : d-K^2≤2*K)
    (root : A*A'=d-P'^2) (step : h*A=P+P') :
    0≤K*(A/(K+P)-addDigit h (A'/(K+P'))) ∧ K*(A/(K+P)-addDigit h (A'/(K+P')))≤2 := by
  let x := A/(K+P)
  let y := A'/(K+P')
  let z := addDigit h y
  let V := h*(K+P')+A'
  let D := (K+P)*V
  have a : x*(K+P)=A := Rat.div_mul_cancel (Rat.ne_of_gt (by grind))
  have b : y*(K+P')=A' := Rat.div_mul_cancel (Rat.ne_of_gt (by grind))
  have yp : 0≤y := by apply Rat.le_of_mul_le_mul_right (c := K+P') _ (by grind); grind only
  have c : z*(h+y)=1 := Rat.div_mul_cancel (Rat.ne_of_gt (by grind))
  have cb := congrArg (fun a : Rat => a*(K+P')) c
  have bz := congrArg (fun a : Rat => z*a) b
  have zv : z*V=K+P' := by dsimp [V]; grind only
  have av := congrArg (fun a : Rat => a*V) a
  have zv' := congrArg (fun a : Rat => a*(K+P)) zv
  have calcA : A*V=(P+P')*(K+P')+(d-P'^2) := by
    dsimp [V]; rw [←step,←root]; grind only
  have id : (x-z)*D=d-K^2 := by dsimp only [D]; grind only
  have hV : K≤V := by
    have := Rat.mul_le_mul_of_nonneg_right h1 (by grind : 0≤K+P'); dsimp [V]; grind only
  have d1 := Rat.mul_le_mul_of_nonneg_left hV (by grind : 0≤K+P)
  have d2 := Rat.mul_le_mul_of_nonneg_right (by grind : K≤K+P) (by grind : 0≤K)
  have dpos := Rat.mul_pos (by grind : 0<K+P) (by grind : 0<V)
  have cap := Rat.mul_le_mul_of_nonneg_left dhi (by grind : 0≤K)
  have pos := Rat.mul_nonneg (by grind : 0≤K) (by grind : 0≤d-K^2)
  have last := congrArg (fun a : Rat => K*a) id
  change 0≤K*(x-z) ∧ K*(x-z)≤2
  constructor <;> apply Rat.le_of_mul_le_mul_right (c := D) _ dpos <;> dsimp only [D] at * <;> grind only

private theorem projection_step {d k : Int} {f : FormTriple} (hk : 1≤k) (lo : k^2<d) (hi : d<(k+1)^2)
    (red : reducedTriple d f) :
    ∃ a : Nat, 1≤a ∧ a≤(2*k).toNat ∧ reducedTriple d (nextForm f a) ∧
      0<cfEval f.1 f.2.1 f.2.2 ((a:Int)+1) ∧
      0≤(k:Rat)*(projectedRoot k f-addDigit a (projectedRoot k (nextForm f a))) ∧
        (k:Rat)*(projectedRoot k f-addDigit a (projectedRoot k (nextForm f a)))≤2 := by
  rcases f with ⟨A,P,Q⟩
  change CFReduced d A P Q at red
  obtain ⟨h,_,hh,c,l,r⟩ := digit_exists (by omega) lo hi red
  have red' := cf_step red hh l r
  have a := red.2.1
  have small := Int.mul_le_mul_of_nonneg_left (show 1≤A by omega) (by omega : 0≤h)
  refine ⟨h.toNat,by omega,by omega,?_,?_,?_⟩
  · simpa [nextForm,reducedTriple,Int.toNat_of_nonneg (by omega : 0≤h)] using red'
  · simpa [Int.toNat_of_nonneg (by omega : 0≤h)] using r
  let A' := Q+2*h*P-h^2*A
  let P' := h*A-P
  have p : 0≤P := by have := red.2.2.2; omega
  have p' : 0≤P' := by have := red'.2.2.2; dsimp [P']; omega
  have ap' : 0<A' := red'.2.1
  have root : A*A'=d-P'^2 := by have e := red'.1; dsimp [A',P']; grind only
  have step : h*A=P+P' := by dsimp [P']; grind only
  have dcap : d-k^2≤2*k := by grind only
  have eqk := Rat.intCast_le_intCast.mpr hk
  have lp := Rat.intCast_le_intCast.mpr p
  have lp' := Rat.intCast_le_intCast.mpr p'
  have la' := Rat.intCast_lt_intCast.mpr ap'
  have lh := Rat.intCast_le_intCast.mpr hh
  have dl := Rat.intCast_le_intCast.mpr (Int.le_of_lt lo)
  have dh := Rat.intCast_le_intCast.mpr dcap
  have rt := congrArg (fun z : Int => (z:Rat)) root
  have st := congrArg (fun z : Int => (z:Rat)) step
  simp only [Rat.intCast_pow,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_mul] at dl dh rt st
  have res := rational_step_error eqk lp lp' la' lh dl dh rt st
  have cast : (h.toNat:Rat)=(h:Rat) := by
    rw [←Rat.intCast_natCast,Int.toNat_of_nonneg (by omega)]
  simpa only [projectedRoot,nextForm,Int.toNat_of_nonneg (by omega : 0≤h),cast,A',P'] using res

/-- A rational projection lies within 4m/k of a depth-2m surviving cylinder,
uniformly for every reduced state, with alphabet bounded by 2k. -/
theorem missed_cylinder_approximation {d k : Int} (hk : 1≤k) (lo : k^2<d) (hi : d<(k+1)^2)
    (miss : ¬TwoOnes d) (m : Nat) (f : FormTriple) (red : reducedTriple d f) :
    ∃ w : List Nat, ∃ t : Rat, PairedWord (2*k).toNat m w ∧ 0≤t ∧ t≤1 ∧
      -(4*(m:Rat))≤(k:Rat)*(projectedRoot k f-wordValue w t) ∧
      (k:Rat)*(projectedRoot k f-wordValue w t)≤4*(m:Rat) := by
  induction m generalizing f with
  | zero =>
    have h := projected_bounds hk lo hi red
    exact ⟨[],_,.nil,h.1,h.2,by simp [wordValue] <;> grind,by simp [wordValue] <;> grind⟩
  | succ m ih =>
    obtain ⟨a,ap,ab,fr,signA,ua,va⟩ := projection_step hk lo hi red
    obtain ⟨b,bp,bb,gr,signB,ub,vb⟩ := projection_step hk lo hi fr
    have avoid : a≠1 ∨ b≠1 := by
      by_cases a1 : a=1
      · right; rintro rfl; subst a
        apply miss
        exact ⟨f.1,f.2.1,f.2.2,red,by simpa using signA,by simpa [nextForm,Int.pow_one] using signB⟩
      · exact Or.inl a1
    obtain ⟨w,t,word,tl,th,le,ge⟩ := ih _ gr
    have tw := wordValue_unit word (show UnitRat t from ⟨tl,th⟩)
    have g := projected_bounds hk lo hi gr
    have u := projected_bounds hk lo hi fr
    have b1 : (1:Rat)≤(b:Rat) := Rat.natCast_le_natCast.mpr bp
    have a1 : (1:Rat)≤(a:Rat) := Rat.natCast_le_natCast.mpr ap
    have h := addDigit_error b1 g.1 tw.1 ⟨le,ge⟩
    have d₁ : -(4*(m:Rat)+2)≤(k:Rat)*(projectedRoot k (nextForm f a)-addDigit b (wordValue w t)) ∧
        (k:Rat)*(projectedRoot k (nextForm f a)-addDigit b (wordValue w t))≤4*(m:Rat)+2 := by grind only
    have h' := addDigit_error a1 u.1 (addDigit_unit b1 tw.1).1 d₁
    refine ⟨a::b::w,t,.cons ap ab bp bb avoid word,tl,th,?_⟩
    simp only [wordValue,Rat.natCast_add]
    grind only

#print axioms missed_cylinder_approximation

def transposeTriple (f : FormTriple) : FormTriple := (f.2.2,f.2.1,f.1)

theorem transpose_reduced {d : Int} {f : FormTriple} (red : reducedTriple d f) :
    reducedTriple d (transposeTriple f) := by
  rcases f with ⟨A,P,Q⟩
  change CFReduced d A P Q at red
  obtain ⟨eq,a,q,l,r⟩ := red
  exact ⟨by change P^2+Q*A=d; grind only,q,a,by change -2*P<Q-A; omega,by change Q-A<2*P; omega⟩

private def Within (u E : Rat) := -E≤u ∧ u≤E
private theorem within_mul_unit {x E a : Rat} (h : Within x E) (u : UnitRat a) : Within (a*x) E := by
  obtain ⟨l,r⟩ := h; obtain ⟨al,ar⟩ := u
  have pos : 0≤E := by grind only
  have lb := Rat.mul_le_mul_of_nonneg_left l al
  have ub := Rat.mul_le_mul_of_nonneg_left r al
  have lim := Rat.mul_le_mul_of_nonneg_right ar pos
  constructor <;> grind only

private theorem projection_residual {d k : Int} (kp : 1≤k) (lo : k^2<d) (hi : d<(k+1)^2)
    (f : FormTriple) (red : reducedTriple d f) :
    let x := projectedRoot k f
    let y := projectedRoot k (transposeTriple f)
    let P : Rat := f.2.1
    let K : Rat := k
    (f.1:Rat)=x*(K+P) ∧ (f.2.2:Rat)=y*(K+P) ∧ 0≤P ∧ P≤K ∧
      0≤P+(K+P)*(x*y)-K ∧ P+(K+P)*(x*y)-K≤2 := by
  rcases f with ⟨A,P,Q⟩
  change CFReduced d A P Q at red
  obtain ⟨he,ap,qp,l,r⟩ := red
  have pp : 0≤P := by omega
  have pk : P≤k := by
    by_cases u : P≤k
    · exact u
    · have s := Int.mul_nonneg (by omega : 0≤P-(k+1)) (by omega : 0≤P+(k+1))
      have z := Int.mul_pos ap qp; grind only
  let x := projectedRoot k (A,P,Q)
  let y := projectedRoot k (Q,P,A)
  let K : Rat := k
  let p : Rat := P
  have pr : 0≤p := Rat.intCast_le_intCast.mpr pp
  have kr : 1≤K := Rat.intCast_le_intCast.mpr kp
  have pos : 0<K+p := by grind
  have xa : x*(K+p)=(A:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have ya : y*(K+p)=(Q:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have eq := congrArg (fun i : Int => (i:Rat)) he
  simp only [Rat.intCast_pow,Rat.intCast_add,Rat.intCast_mul] at eq
  have residual : (p+(K+p)*(x*y)-K)*(K+p)=(d:Rat)-K^2 := by
    calc (p+(K+p)*(x*y)-K)*(K+p) = p^2-K^2+(x*(K+p))*(y*(K+p)) := by grind only
         _ = _ := by rw [xa,ya]; dsimp [p,K]; grind only
  have low := Rat.intCast_le_intCast.mpr (Int.le_of_lt lo)
  have cap : d-k^2≤2*k := by grind only
  have up := Rat.intCast_le_intCast.mpr cap
  simp only [Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_mul] at low up
  refine ⟨xa.symm,ya.symm,pr,Rat.intCast_le_intCast.mpr pk,?_,?_⟩ <;>
    change _ ≤ _ <;> apply Rat.le_of_mul_le_mul_right (c := K+p) _ pos
  · change 0*(K+p)≤(p+(K+p)*(x*y)-K)*(K+p)
    rw [residual]; dsimp [K]; grind only
  · change (p+(K+p)*(x*y)-K)*(K+p)≤2*(K+p)
    rw [residual]; dsimp [K,p] at *; grind only

private theorem inverse_projection_bound {K p q x y u v E : Rat} (kp : 0<K) (p0 : 0≤p) (pk : p≤K)
    (_xu : UnitRat x) (yu : UnitRat y) (uu : UnitRat u) (vu : UnitRat v)
    (r : 0≤p+(K+p)*(x*y)-K ∧ p+(K+p)*(x*y)-K≤2)
    (s : 0≤q+(K+q)*(u*v)-K ∧ q+(K+q)*(u*v)-K≤2)
    (hx : Within (K*(x-u)) E) (hy : Within (K*(y-v)) E) :
    Within (x*(K+p)-u*(K+q)) (6*E+2) ∧ Within (p-q) (6*E+2) ∧
      Within (y*(K+p)-v*(K+q)) (6*E+2) := by
  have hcross : Within (K*(x*y-u*v)) (2*E) := by
    obtain ⟨l,r⟩ := within_mul_unit hx yu
    obtain ⟨l',r'⟩ := within_mul_unit hy uu
    constructor <;> grind only
  have factor (a T : Rat) (h : Within (K*a) T) : Within ((K+p)*a) (2*T) := by
    have norm : UnitRat (p/K) := by
      have eq := Rat.div_mul_cancel (a := p) (Rat.ne_of_gt kp)
      constructor <;> apply Rat.le_of_mul_le_mul_right (c := K) _ kp <;> grind only
    have eq := Rat.div_mul_cancel (a := p) (Rat.ne_of_gt kp)
    obtain ⟨l,r⟩ := within_mul_unit h norm
    obtain ⟨a₁,a₂⟩ := h
    have e := congrArg (fun z : Rat => z*a) eq
    constructor <;> grind only
  obtain ⟨pl,pu⟩ := factor _ _ hcross
  have pq : Within (p-q) (4*E+2) := by
    have low := Rat.mul_nonneg uu.1 vu.1
    by_cases l : 0≤p-q
    · have := Rat.mul_nonneg l low
      obtain ⟨_,_⟩ := hx; constructor <;> grind only
    · have := Rat.mul_nonneg (by grind : 0≤q-p) low
      obtain ⟨_,_⟩ := hx; constructor <;> grind only
  have first (a b : Rat) (hb : UnitRat b) (h : Within (K*(a-b)) E) :
      Within (a*(K+p)-b*(K+q)) (6*E+2) := by
    obtain ⟨l,r⟩ := factor _ _ h
    obtain ⟨l',r'⟩ := within_mul_unit pq hb
    constructor <;> grind only
  refine ⟨first x u uu hx,?_,first y v vu hy⟩
  obtain ⟨a,b⟩ := pq; obtain ⟨_,_⟩ := hx
  constructor <;> grind only

/-- Control in both rational projections controls every original coefficient,
even when an endpoint approaches zero. -/
theorem coefficients_close_of_projections {d k : Int} (kp : 1≤k) (lo : k^2<d) (hi : d<(k+1)^2)
    {f g : FormTriple} (rf : reducedTriple d f) (rg : reducedTriple d g) (E : Nat)
    (close : ∀ (a b : FormTriple), (a=f ∧ b=g) ∨ (a=transposeTriple f ∧ b=transposeTriple g) →
      -(E:Rat)≤(k:Rat)*(projectedRoot k a-projectedRoot k b) ∧ (k:Rat)*(projectedRoot k a-projectedRoot k b)≤(E:Rat)) :
    coefficientsClose (6*E+2) f g := by
  obtain ⟨xa,ya,p0,pk,l,r⟩ := projection_residual kp lo hi f rf
  obtain ⟨ua,va,_,_,l',r'⟩ := projection_residual kp lo hi g rg
  have x := projected_bounds kp lo hi rf
  have y := projected_bounds kp lo hi (transpose_reduced rf)
  have u := projected_bounds kp lo hi rg
  have v := projected_bounds kp lo hi (transpose_reduced rg)
  have bound := inverse_projection_bound (Rat.intCast_lt_intCast.mpr (by omega : 0<k)) p0 pk x y u v
    ⟨l,r⟩ ⟨l',r'⟩ (close _ _ (Or.inl ⟨rfl,rfl⟩)) (close _ _ (Or.inr ⟨rfl,rfl⟩))
  rw [←xa,←ua,←ya,←va] at bound
  have absInt {a b : Int} (h : Within ((a:Rat)-(b:Rat)) (6*(E:Rat)+2)) : (a-b).natAbs≤6*E+2 := by
    obtain ⟨l,u⟩ := h
    have cast : (((6*E+2:Nat):Int):Rat)=6*(E:Rat)+2 := by simp [Rat.intCast_natCast]
    rw [←cast,←Rat.intCast_sub] at l u
    rw [←Rat.intCast_neg] at l
    have lo := Rat.intCast_le_intCast.mp l; have hi := Rat.intCast_le_intCast.mp u
    rcases Int.natAbs_eq (a-b) with s|s <;> omega
  exact ⟨absInt bound.1,absInt bound.2.1,absInt bound.2.2⟩

#print axioms coefficients_close_of_projections

private def digitWeight (a : Nat) := 8^(a.log2/2)

private theorem weight_block {i j : Nat} (l : 4^j≤i) (r : i<4^(j+1)) : digitWeight i=8^j := by
  have pos := Nat.pow_pos (n := j) (by decide : 0<4)
  have conv (e : Nat) : 4^e=2^(2*e) := by rw [Nat.pow_mul]
  have nz : i≠0 := by omega
  rw [conv] at l r
  have lo := (Nat.le_log2 nz).mpr l
  have hi := (Nat.log2_lt nz).mpr r
  simp [digitWeight,show i.log2/2=j by omega]

private theorem weight_power {a : Nat} (ha : 0<a) : (digitWeight a)^2≤a^3 := by
  let j := a.log2/2
  have l : 4^j≤a := by
    rw [show 4^j=(2^2)^j by rfl,←Nat.pow_mul]
    apply (Nat.le_log2 (by omega)).mp; dsimp [j]; omega
  have p := Nat.pow_le_pow_left l 3
  change (8^j)^2≤_
  calc (8^j)^2 = (4^j)^3 := by
         rw [show (8:Nat)=2^3 by decide,show (4:Nat)=2^2 by decide,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul]
         congr 1; omega
       _ ≤ _ := p

private theorem digitSum_mono_index (f : Nat → Rat) (non : ∀ a, 0≤f a) {i j : Nat} (ij : i≤j) :
    digitSum f i≤digitSum f j := by
  induction j with
  | zero =>
    have eq : i=0 := by omega
    subst i; exact Rat.le_refl
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e]; exact Rat.le_refl
    have h := ih (by omega)
    have s := non (j+1)
    change _≤digitSum f j+f (j+1)
    grind only

private theorem digitSum_constant_range (f : Nat → Rat) (m n : Nat) (c : Rat)
    (h : ∀ i : Nat, m<i → i≤m+n → f i=c) : digitSum f (m+n)=digitSum f m+(n:Rat)*c := by
  induction n with
  | zero => simp <;> grind only
  | succ n ih =>
    change digitSum f (m+n)+f (m+n+1)=_
    rw [ih (by intro i l u; exact h i l (by omega)),h (m+n+1) (by omega) (by omega)]
    simp only [Rat.natCast_add]; grind only

/-- The digit weights are square-bounded by a³ and their reciprocals sum
to at most 6 over any finite alphabet. Both estimates include large digits. -/
theorem digit_weight_bounds (M : Nat) :
    (∀ i : Nat, 0<i → (8^(i.log2/2))^2≤i^3) ∧
    digitSum (fun i : Nat => 1/((8^(i.log2/2):Nat):Rat)) M≤6 := by
  let f (i : Nat) : Rat := 1/(digitWeight i:Rat)
  have pos (i : Nat) : (0:Rat)<(digitWeight i:Rat) :=
    Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide : 0<8))
  have non (i : Nat) : 0≤f i := by
    have h := Rat.inv_pos.mpr (pos i)
    simpa only [f,Rat.div_def,Rat.one_mul] using Rat.le_of_lt h
  have exactBlocks (j : Nat) : digitSum f (4^j-1) + 6/((2^j:Nat):Rat)=6 := by
    induction j with
    | zero => simp [digitSum] <;> grind only
    | succ j ih =>
      let a := 4^j
      let b := 8^j
      let c := 2^j
      have ap : 0<a := Nat.pow_pos (by decide)
      have bp : 0<b := Nat.pow_pos (by decide)
      have cp : 0<c := Nat.pow_pos (by decide)
      have split : 4^(j+1)-1=(a-1)+3*a := by rw [Nat.pow_succ]; dsimp [a] at *; omega
      have fill := digitSum_constant_range f (a-1) (3*a) (1/(b:Rat)) (by
        intro i l r
        dsimp only [f,b]
        rw [weight_block (j := j) (by change a≤i; omega) (by rw [Nat.pow_succ]; change i<a*4; omega)])
      have ac : a*c=b := by dsimp [a,b,c]; rw [←Nat.mul_pow]
      have R : (a:Rat)*(c:Rat)=(b:Rat) := by rw [←Rat.natCast_mul,ac]
      have r := Rat.div_mul_cancel (a := (1:Rat)) (Rat.ne_of_gt (Rat.natCast_lt_natCast.mpr bp))
      have s := Rat.div_mul_cancel (a := (6:Rat)) (Rat.ne_of_gt (Rat.natCast_lt_natCast.mpr cp))
      have s' := Rat.div_mul_cancel (a := (6:Rat)) (Rat.ne_of_gt (Rat.mul_pos (Rat.natCast_lt_natCast.mpr cp) (by grind : (0:Rat)<2)))
      have term : ((3*a:Nat):Rat)*(1/(b:Rat))*(c:Rat)=3 := by
        rw [Rat.natCast_mul]
        calc (3:Rat)*(a:Rat)*(1/(b:Rat))*(c:Rat) = 3*(1/(b:Rat))*((a:Rat)*(c:Rat)) := by grind only
             _ = _ := by rw [R]; grind only
      rw [split,fill]
      rw [Nat.pow_succ 2]
      simp only [Rat.natCast_mul] at term ⊢
      change digitSum f (a-1)+_+6/((c:Rat)*2)=6
      change digitSum f (a-1)+6/(c:Rat)=6 at ih
      have eq := congrArg (fun x : Rat => x*((c:Rat)*2)) ih
      have eq' := congrArg (fun x : Rat => x*2) s
      apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right (c := (c:Rat)*2) _ (Rat.mul_pos (Rat.natCast_lt_natCast.mpr cp) (by grind)) <;> grind only
  have big : M≤4^(M+1)-1 := by have := Nat.lt_pow_self (n := M+1) (a := 4) (by decide); omega
  have cap := digitSum_mono_index f non big
  have h := exactBlocks (M+1)
  have positive : (0:Rat)<((2^(M+1):Nat):Rat) := Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide))
  have frac := Rat.div_mul_cancel (a := (6:Rat)) (Rat.ne_of_gt positive)
  have last : 0≤6/((2^(M+1):Nat):Rat) := by apply Rat.le_of_mul_le_mul_right (c := ((2^(M+1):Nat):Rat)) _ positive; grind only
  exact ⟨fun i hi => weight_power hi,by change digitSum f M≤6; grind only⟩


private structure CylinderState where
  p : Rat
  u : Rat
  q : Nat
  r : Nat
  W : Nat

private def goodCylinder (s : CylinderState) : Prop :=
  0<s.q ∧ s.r≤s.q ∧ 0<s.W ∧ s.W^2≤s.q^3 ∧
    (s.p*s.r-s.u*s.q=1 ∨ s.p*s.r-s.u*s.q= -1)

private def cylinderStep (s : CylinderState) (i : Nat) : CylinderState :=
  ⟨(i:Rat)*s.p+s.u,s.p,i*s.q+s.r,s.q,s.W*8^(i.log2/2)⟩

private theorem step_good {s : CylinderState} (g : goodCylinder s) {i : Nat} (ip : 1≤i) :
    goodCylinder (cylinderStep s i) := by
  obtain ⟨qp,rq,wp,wq,det⟩ := g
  have qpos := Nat.mul_pos ip qp
  have lo := Nat.mul_le_mul_right s.q ip
  have weight := (digit_weight_bounds 1).1 i ip
  have less := Nat.pow_le_pow_left (Nat.le_add_right (i*s.q) s.r) 3
  have prod := Nat.mul_le_mul wq weight
  refine ⟨by change 0<i*s.q+s.r; omega,by change s.q≤i*s.q+s.r; omega,
    Nat.mul_pos wp (Nat.pow_pos (by decide)),?_,?_⟩
  · change (s.W*8^(i.log2/2))^2≤(i*s.q+s.r)^3
    rw [Nat.mul_pow] at less ⊢ <;> grind only
  · dsimp [cylinderStep]; simp only [Rat.natCast_add,Rat.natCast_mul]
    rcases det with h|h
    · right; grind only
    · left; grind only

private def cylinderValue (s : CylinderState) (x : Rat) : Rat :=
  (s.p+s.u*x)/((s.q:Rat)+(s.r:Rat)*x)

private theorem value_mul {s : CylinderState} (g : goodCylinder s) {x : Rat} (xp : 0≤x) :
    cylinderValue s x*((s.q:Rat)+(s.r:Rat)*x)=s.p+s.u*x := by
  have qp : (0:Rat)<s.q := Rat.natCast_lt_natCast.mpr g.1
  have rp : (0:Rat)≤s.r := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have h := Rat.mul_nonneg rp xp
  exact Rat.div_mul_cancel (Rat.ne_of_gt (by grind))

private theorem step_value {s : CylinderState} (g : goodCylinder s) {i : Nat} (ip : 1≤i)
    {x : Rat} (xp : 0≤x) : cylinderValue s (addDigit i x)=cylinderValue (cylinderStep s i) x := by
  let y := addDigit i x
  let z := cylinderValue s y
  have ih : (1:Rat)≤i := Rat.natCast_le_natCast.mpr ip
  have den : 0<(i:Rat)+x := by grind
  have yid : y*((i:Rat)+x)=1 := Rat.div_mul_cancel (Rat.ne_of_gt den)
  have lp := (addDigit_unit ih xp).1
  have left := value_mul g lp
  change z*((s.q:Rat)+(s.r:Rat)*y)=s.p+s.u*y at left
  have right := value_mul (step_good g ip) xp
  let B := (i:Rat)*s.q+s.r+(s.q:Rat)*x
  have r : cylinderValue (cylinderStep s i) x*B=(i:Rat)*s.p+s.u+s.p*x := by
    simpa only [cylinderStep,Rat.natCast_add,Rat.natCast_mul,B] using right
  have id : ((s.q:Rat)+(s.r:Rat)*y)*((i:Rat)+x)=B := by
    calc _ = (s.q:Rat)*((i:Rat)+x)+(s.r:Rat)*(y*((i:Rat)+x)) := by grind only
         _ = _ := by rw [yid]; dsimp [B]; grind only
  have lhs : z*B=(i:Rat)*s.p+s.u+s.p*x := by
    rw [←id,←Rat.mul_assoc,left]
    calc _ = s.p*((i:Rat)+x)+s.u*(y*((i:Rat)+x)) := by grind only
         _ = _ := by rw [yid]; grind only
  have qpos : (0:Rat)<s.q := Rat.natCast_lt_natCast.mpr g.1
  have rp : (0:Rat)≤s.r := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have bp : 0<B := by
    have a := Rat.mul_pos (by grind : 0<(i:Rat)) qpos
    have b := Rat.mul_nonneg (Rat.le_of_lt qpos) xp
    dsimp [B]; grind only
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right (c := B) _ bp <;> change _ ≤ _ <;> rw [lhs,r] <;> exact Rat.le_refl

private def cellBall (center radius : Rat) : List Int :=
  (intInterval (radius.floor.toNat+2)).map fun t => t+center.floor

private theorem cellBall_mem {x c r : Rat} (hr : 0≤r) (h : Within (x-c) r) : x.floor∈cellBall c r := by
  have r0 : 0≤r.floor := Rat.le_floor_iff.mpr hr
  have xl := Rat.floor_le x; have xu := Rat.lt_floor_add_one x
  have cl := Rat.floor_le c; have cu := Rat.lt_floor_add_one c
  have ru := Rat.lt_floor_add_one r
  simp only [Rat.intCast_add,Rat.intCast_one] at xu cu ru
  obtain ⟨hl,hu⟩ := h
  have l : -r.floor-2≤x.floor-c.floor := Rat.intCast_le_intCast.mp (by simp only [Rat.intCast_sub,Rat.intCast_neg]; grind only)
  have u : x.floor-c.floor≤r.floor+2 := Rat.intCast_le_intCast.mp (by simp only [Rat.intCast_sub,Rat.intCast_add]; grind only)
  apply List.mem_map.mpr
  refine ⟨x.floor-c.floor,mem_intInterval ?_,by omega⟩
  rcases Int.natAbs_eq (x.floor-c.floor) with s|s <;> omega

private theorem cellBall_size {c r : Rat} (hr : 0≤r) : ((cellBall c r).length:Rat)≤2*r+5 := by
  have r0 : 0≤r.floor := Rat.le_floor_iff.mpr hr
  have cast : (r.floor.toNat:Rat)=(r.floor:Rat) := by rw [←Rat.intCast_natCast,Int.toNat_of_nonneg r0]
  have l := Rat.floor_le r
  simp only [cellBall,intInterval,List.length_map,List.length_range,Rat.natCast_add,Rat.natCast_mul,cast]
  grind only

private def cellCenter (N : Nat) (s : CylinderState) := (N:Rat)*(s.p/(s.q:Rat))
private def leafRadius (K : Nat) (s : CylinderState) := (K:Rat)^4/(s.q:Rat)^2
private def tailRadius (K : Nat) (s : CylinderState) := 2*(K:Rat)^2/(s.q:Rat)
private def leafCells (K : Nat) (s : CylinderState) := cellBall (cellCenter (K^4) s) (leafRadius K s)
private def tailCells (K : Nat) (s : CylinderState) := cellBall (cellCenter (K^4) s) (tailRadius K s)

private theorem cylinder_deviation {s : CylinderState} (g : goodCylinder s) {x : Rat} (xp : 0≤x) :
    let e := cylinderValue s x-s.p/(s.q:Rat)
    Within (e*(s.q:Rat)^2) x := by
  have qp : (0:Rat)<s.q := Rat.natCast_lt_natCast.mpr g.1
  have rp : (0:Rat)≤s.r := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have div := Rat.div_mul_cancel (a := s.p) (Rat.ne_of_gt qp)
  have v := value_mul g xp
  let a := cylinderValue s x
  let b := s.p/(s.q:Rat)
  let D := (s.q:Rat)+(s.r:Rat)*x
  have xd := Rat.mul_nonneg rp xp
  have dp : 0<D := by dsimp [D]; grind only
  have ev : a*D=s.p+s.u*x := v
  have eb : b*(s.q:Rat)=s.p := div
  have h : (a-b)*(s.q:Rat)*D=(s.u*s.q-s.p*s.r)*x := by
    calc _ = (a*D)*s.q-(b*s.q)*D := by grind only
         _ = _ := by rw [ev,eb]; dsimp [D]; grind only
  have sig := g.2.2.2.2
  have step : -x≤(a-b)*(s.q:Rat)*D ∧ (a-b)*(s.q:Rat)*D≤x := by
    rw [h]; rcases sig with det|det <;> have := congrArg (fun t : Rat => t*x) det <;> grind only
  have pos := Rat.mul_nonneg xp xd
  have low := Rat.mul_le_mul_of_nonneg_right step.1 (Rat.le_of_lt qp)
  have top := Rat.mul_le_mul_of_nonneg_right step.2 (Rat.le_of_lt qp)
  change Within ((a-b)*(s.q:Rat)^2) x
  constructor <;> apply Rat.le_of_mul_le_mul_right (c := D) _ dp <;>
    dsimp [D] at * <;> grind only

private theorem radius_data (K : Nat) {s : CylinderState} (g : goodCylinder s) :
    0≤leafRadius K s ∧ 0≤tailRadius K s ∧ leafRadius K s*(s.q:Rat)^2=(K:Rat)^4 ∧
    tailRadius K s*(s.q:Rat)=2*(K:Rat)^2 := by
  have qp : (0:Rat)<s.q := Rat.natCast_lt_natCast.mpr g.1
  have pp := Rat.pow_pos (n := 2) qp
  have a : leafRadius K s*(s.q:Rat)^2=(K:Rat)^4 := Rat.div_mul_cancel (Rat.ne_of_gt pp)
  have b : tailRadius K s*(s.q:Rat)=2*(K:Rat)^2 := Rat.div_mul_cancel (Rat.ne_of_gt qp)
  have nn : (0:Rat)≤K := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have h := Rat.pow_nonneg (n := 4) nn; have h' := Rat.pow_nonneg (n := 2) nn
  exact ⟨Rat.le_of_mul_le_mul_right (by rw [a]; grind only) pp,Rat.le_of_mul_le_mul_right (by rw [b]; grind only) qp,a,b⟩

private theorem leaf_contains (K : Nat) {s : CylinderState} (g : goodCylinder s) {x : Rat} (xu : UnitRat x) :
    ((K:Rat)^4*cylinderValue s x).floor∈leafCells K s := by
  have r := radius_data K g
  apply cellBall_mem r.1
  obtain ⟨l,u⟩ := cylinder_deviation g xu.1
  have nn := Rat.pow_nonneg (n := 4) (Rat.natCast_le_natCast.mpr (Nat.zero_le K))
  have h := Rat.mul_le_mul_of_nonneg_left xu.2 nn
  have lo := Rat.mul_le_mul_of_nonneg_left l nn
  have hi := Rat.mul_le_mul_of_nonneg_left u nn
  have eq := r.2.2.1
  have qp := Rat.pow_pos (n := 2) (Rat.natCast_lt_natCast.mpr g.1)
  dsimp only [cellCenter]; simp only [Rat.natCast_pow]
  constructor <;> apply Rat.le_of_mul_le_mul_right (c := (s.q:Rat)^2) _ qp <;> grind only

private theorem tail_contains {K i : Nat} {s : CylinderState} (g : goodCylinder s) (ip : 1≤i)
    (jump : K^2<(cylinderStep s i).q) {x : Rat} (xu : UnitRat x) :
    ((K:Rat)^4*cylinderValue s (addDigit i x)).floor∈tailCells K s := by
  have i1 : (1:Rat)≤i := Rat.natCast_le_natCast.mpr ip
  have qp : (0:Rat)<s.q := Rat.natCast_lt_natCast.mpr g.1
  have rq : (s.r:Rat)≤s.q := Rat.natCast_le_natCast.mpr g.2.1
  have rz := Rat.natCast_lt_natCast.mpr jump
  simp only [cylinderStep,Rat.natCast_pow,Rat.natCast_mul,Rat.natCast_add] at rz
  have iq := Rat.mul_le_mul_of_nonneg_right i1 (Rat.le_of_lt qp)
  have dpos : 0<(i:Rat)+x := by obtain ⟨_,_⟩ := xu; grind
  let y := addDigit i x
  have yp := (addDigit_unit i1 xu.1).1
  have yi : y*((i:Rat)+x)=1 := Rat.div_mul_cancel (Rat.ne_of_gt dpos)
  have xx := Rat.mul_nonneg (Rat.le_of_lt qp) xu.1
  have cap : (K:Rat)^2*y≤2*(s.q:Rat) := by
    apply Rat.le_of_mul_le_mul_right (c := (i:Rat)+x) _ dpos
    have h := congrArg (fun v : Rat => (K:Rat)^2*v) yi
    grind only
  obtain ⟨l,u⟩ := cylinder_deviation g yp
  have r := radius_data K g
  apply cellBall_mem r.2.1
  have kp := Rat.pow_nonneg (n := 2) (Rat.natCast_le_natCast.mpr (Nat.zero_le K))
  have k4 := Rat.pow_nonneg (n := 4) (Rat.natCast_le_natCast.mpr (Nat.zero_le K))
  have lo := Rat.mul_le_mul_of_nonneg_left l k4; have hi := Rat.mul_le_mul_of_nonneg_left u k4
  have cap' := Rat.mul_le_mul_of_nonneg_left cap kp
  have er := congrArg (fun t : Rat => t*(s.q:Rat)) r.2.2.2
  have pp := Rat.pow_pos (n := 2) qp
  dsimp only [cellCenter]; simp only [Rat.natCast_pow]
  constructor <;> apply Rat.le_of_mul_le_mul_right (c := (s.q:Rat)^2) _ pp <;> grind only


private theorem leaf_size {K : Nat} {s : CylinderState} (g : goodCylinder s) (small : s.q≤K^2) :
    ((leafCells K s).length:Rat)≤(14*(K:Rat)^4)*cylinderLength s.q s.r := by
  have qp : (0:Rat)<s.q := Rat.natCast_lt_natCast.mpr g.1
  have rp : (0:Rat)≤s.r := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have rq : (s.r:Rat)≤s.q := Rat.natCast_le_natCast.mpr g.2.1
  have s' := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_left small 2)
  simp only [Rat.natCast_pow] at s'
  have qpow := Rat.pow_pos (n := 2) qp
  have rr := radius_data K g
  let v := leafRadius K s
  have ve : v*(s.q:Rat)^2=(K:Rat)^4 := rr.2.2.1
  have big : 1≤v := by apply Rat.le_of_mul_le_mul_right (c := (s.q:Rat)^2) _ qpow; rw [ve]; grind only
  let D := (s.q:Rat)*((s.q:Rat)+s.r)
  have dpos : 0<D := Rat.mul_pos qp (by grind)
  have eq : cylinderLength s.q s.r*D=1 := Rat.div_mul_cancel (Rat.ne_of_gt dpos)
  have dsmall : D≤2*(s.q:Rat)^2 := by
    have := Rat.mul_le_mul_of_nonneg_left rq (Rat.le_of_lt qp)
    dsimp [D]; grind only
  have h := Rat.mul_le_mul_of_nonneg_left dsmall rr.1
  have size := cellBall_size (c := cellCenter (K^4) s) rr.1
  have mult := congrArg (fun t : Rat => (14*(K:Rat)^4)*t) eq
  change ((leafCells K s).length:Rat)≤_ at size
  have intermediate : ((leafCells K s).length:Rat)≤7*v := by change _≤2*v+5 at size; grind only
  apply Rat.le_trans intermediate
  apply Rat.le_of_mul_le_mul_right (c := D) _ dpos
  change v*D≤v*(2*(s.q:Rat)^2) at h
  grind only

private theorem tail_size {K : Nat} {s : CylinderState} (g : goodCylinder s) (small : s.q≤K^2) :
    ((tailCells K s).length:Rat)*(s.W:Rat)≤9*(K:Rat)^3 := by
  have data := radius_data K g
  obtain ⟨qp,rq,wp,pw,_⟩ := g
  have h : s.W≤K*s.q := by
    have cap := Nat.mul_le_mul_right (s.q^2) small
    by_cases good : s.W≤K*s.q
    · exact good
    · have bad := Nat.pow_lt_pow_left (by omega : K*s.q<s.W) (by decide : 2≠0)
      rw [Nat.mul_pow] at bad; grind only
  have sqr : (s.q:Rat)≤(K:Rat)^2 := by simpa only [Rat.natCast_pow] using Rat.natCast_le_natCast.mpr small
  have ww : (s.W:Rat)≤(K:Rat)*s.q := by simpa only [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr h
  have q0 : (0:Rat)<s.q := Rat.natCast_lt_natCast.mpr qp
  have w0 : (0:Rat)<s.W := Rat.natCast_lt_natCast.mpr wp
  have comp := cellBall_size (c := cellCenter (K^4) s) data.2.1
  change ((tailCells K s).length:Rat)≤2*tailRadius K s+5 at comp
  have z := Rat.mul_le_mul_of_nonneg_right comp (Rat.le_of_lt q0)
  have e := data.2.2.2
  have row : ((tailCells K s).length:Rat)*s.q≤9*(K:Rat)^2 := by grind only
  have a := Rat.mul_le_mul_of_nonneg_right row (Rat.le_of_lt w0)
  have kpos := Rat.pow_nonneg (n := 2) (Rat.natCast_le_natCast.mpr (Nat.zero_le K))
  have b := Rat.mul_le_mul_of_nonneg_left ww (by grind : 0≤9*(K:Rat)^2)
  apply Rat.le_of_mul_le_mul_right (c := (s.q:Rat)) _ q0
  grind only

private def digitConcat (f : Nat → List α) : Nat → List α
  | 0 => []
  | M+1 => digitConcat f M ++ f (M+1)

private theorem digitConcat_intro {f : Nat → List α} {i : Nat} (M : Nat) (ip : 1≤i) (hi : i≤M)
    {x : α} (h : x∈f i) : x∈digitConcat f M := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases eq : i=m+1
    · exact List.mem_append_right _ (eq ▸ h)
    · exact List.mem_append_left _ (ih (by omega))

private theorem length_digitConcat (f : Nat → List α) (M : Nat) :
    ((digitConcat f M).length:Rat)=digitSum (fun i => ((f i).length:Rat)) M := by
  induction M with
  | zero => rfl
  | succ m ih => simp only [digitConcat,List.length_append,Rat.natCast_add,ih,digitSum]

private def leafForest (K M : Nat) : Nat → CylinderState → List Int
  | 0,s => if s.q≤K^2 then leafCells K s else []
  | m+1,s => digitConcat (fun a => digitConcat (fun b =>
      if a=1 ∧ b=1 then [] else leafForest K M m (cylinderStep (cylinderStep s a) b)) M) M

private def tailForest (K M : Nat) : Nat → CylinderState → List Int
  | 0,_ => []
  | l+1,s => (if s.q≤K^2 then tailCells K s else []) ++
      digitConcat (fun a => tailForest K M l (cylinderStep s a)) M

private theorem leafForest_size (K M m : Nat) {s : CylinderState} (g : goodCylinder s) :
    ((leafForest K M m s).length:Rat)≤(14*(K:Rat)^4)*survivingMass M m s.q s.r := by
  induction m generalizing s with
  | zero =>
    by_cases small : s.q≤K^2
    · simpa only [leafForest,if_pos small,survivingMass] using leaf_size g small
    · simp only [leafForest,if_neg small,List.length_nil,survivingMass]
      have q0 : (0:Rat)<s.q := Rat.natCast_lt_natCast.mpr g.1
      have r0 : (0:Rat)≤s.r := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
      have p := Rat.inv_pos.mpr (Rat.mul_pos q0 (by grind : 0<(s.q:Rat)+s.r))
      have k0 := Rat.pow_nonneg (n := 4) (Rat.natCast_le_natCast.mpr (Nat.zero_le K))
      have := Rat.mul_nonneg (by grind : 0≤14*(K:Rat)^4) (Rat.le_of_lt p)
      change 0≤_
      simpa only [cylinderLength,Rat.div_def,Rat.one_mul] using this
  | succ m ih =>
    simp only [leafForest,length_digitConcat,survivingMass]
    rw [←digitSum_scale]
    apply digitSum_le
    intro a ap _
    rw [←digitSum_scale]
    apply digitSum_le
    intro b bp _
    by_cases skip : a=1 ∧ b=1
    · simp [skip]
    · simp only [skip,if_false]
      simpa only [cylinderStep,Rat.natCast_mul,Rat.natCast_add] using ih (step_good (step_good g ap) bp)

private theorem tailForest_size (K M l : Nat) {s : CylinderState} (g : goodCylinder s) :
    ((tailForest K M l s).length:Rat)*(s.W:Rat)≤9*(7:Rat)^l*(K:Rat)^3 := by
  induction l generalizing s with
  | zero =>
    have kp := Rat.pow_nonneg (n := 3) (Rat.natCast_le_natCast.mpr (Nat.zero_le K))
    simp [tailForest] <;> grind only
  | succ l ih =>
    let A : Rat := 9*7^l*(K:Rat)^3
    have nK := Rat.pow_nonneg (n := 3) (Rat.natCast_le_natCast.mpr (Nat.zero_le K))
    have powers (n : Nat) : (1:Rat)≤7^n := by
      induction n with
      | zero => simp
      | succ l ih => rw [Rat.pow_succ]; grind only
    have pl := powers l
    have Ap : 0≤A := Rat.mul_nonneg (by grind) nK
    let children (a : Nat) := tailForest K M l (cylinderStep s a)
    let head : List Int := if s.q≤K^2 then tailCells K s else []
    have first : (head.length:Rat)*(s.W:Rat)≤9*(K:Rat)^3 := by
      by_cases small : s.q≤K^2
      · simpa only [head,if_pos small] using tail_size g small
      · simp [head,small]; grind only
    have term (i : Nat) (ip : 1≤i) : (s.W:Rat)*((children i).length:Rat)≤A*(1/((8^(i.log2/2):Nat):Rat)) := by
      let w := 8^(i.log2/2)
      have wp : (0:Rat)<(w:Rat) := Rat.natCast_lt_natCast.mpr (Nat.pow_pos (by decide : 0<8))
      have inv := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt wp)
      have h := ih (step_good g ip)
      change ((children i).length:Rat)*((s.W*w:Nat):Rat)≤A at h
      rw [Rat.natCast_mul] at h
      have e := congrArg (fun x : Rat => A*x) inv
      apply Rat.le_of_mul_le_mul_right (c := (w:Rat)) _ wp
      change _≤A*(1/(w:Rat))*(w:Rat)
      grind only
    have count := digitSum_le M (f := fun i => (s.W:Rat)*((children i).length:Rat))
      (g := fun i => A*(1/((8^(i.log2/2):Nat):Rat))) (fun i ip _ => term i ip)
    rw [digitSum_scale,digitSum_scale,←length_digitConcat] at count
    have all := Rat.mul_le_mul_of_nonneg_left (digit_weight_bounds M).2 Ap
    have pk := Rat.mul_le_mul_of_nonneg_right pl nK
    change (((head++digitConcat children M).length:Nat):Rat)*(s.W:Rat)≤_
    rw [List.length_append,Rat.natCast_add,Rat.pow_succ]
    dsimp only [A] at count all; grind only


private theorem cover_word {M m w} (word : PairedWord M m w) (K : Nat) {s : CylinderState}
    (g : goodCylinder s) (small : s.q≤K^2) {x : Rat} (xu : UnitRat x) :
    ((K:Rat)^4*cylinderValue s (wordValue w x)).floor∈leafForest K M m s++tailForest K M (2*m) s := by
  induction word generalizing s with
  | nil => exact List.mem_append_left _ (by simpa only [leafForest,if_pos small,wordValue] using leaf_contains K g xu)
  | @cons a b m w a₀ a₁ b₀ b₁ avoid word ih =>
    let U := cylinderStep s a
    let V := cylinderStep U b
    let y := wordValue w x
    let z := addDigit b y
    let N := (K:Rat)^4
    have yu := wordValue_unit word xu
    have zu := addDigit_unit (Rat.natCast_le_natCast.mpr b₀) yu.1
    have ug : goodCylinder U := step_good g a₀
    have vg : goodCylinder V := step_good ug b₀
    have step₁ : cylinderValue s (wordValue (a::b::w) x)=cylinderValue U z := step_value g a₀ zu.1
    have step₂ : cylinderValue U z=cylinderValue V y := step_value ug b₀ yu.1
    let index := (N*cylinderValue s (wordValue (a::b::w) x)).floor
    have eq₁ : index=(N*cylinderValue U z).floor := by dsimp only [index]; rw [step₁]
    have eq₂ : index=(N*cylinderValue V y).floor := by rw [eq₁,step₂]
    change index∈_
    rw [show 2*(m+1)=2*m+1+1 by omega]
    by_cases ucap : U.q≤K^2
    · by_cases vcap : V.q≤K^2
      · have inner := ih vg vcap
        change (N*cylinderValue V y).floor∈_ at inner
        rw [←eq₂] at inner
        rcases List.mem_append.mp inner with l|r
        · apply List.mem_append_left
          have ns : ¬(a=1 ∧ b=1) := by omega
          apply digitConcat_intro M a₀ a₁
          apply digitConcat_intro M b₀ b₁
          simpa only [if_neg ns] using l
        · apply List.mem_append_right
          apply List.mem_append_right
          apply digitConcat_intro M a₀ a₁
          apply List.mem_append_right
          exact digitConcat_intro M b₀ b₁ r
      · apply List.mem_append_right
        apply List.mem_append_right
        apply digitConcat_intro M a₀ a₁
        apply List.mem_append_left
        change index ∈ (if U.q≤K^2 then tailCells K U else [])
        rw [if_pos ucap,eq₁]
        exact tail_contains ug b₀ (by omega : K^2<V.q) yu
    · apply List.mem_append_right
      apply List.mem_append_left
      rw [if_pos small]
      exact tail_contains g a₀ (by omega : K^2<U.q) zu

private def startCylinder : CylinderState := ⟨0,1,1,0,1⟩
private theorem start_good : goodCylinder startCylinder := by
  simp [startCylinder,goodCylinder] <;> grind

/-- An explicit list of grid cells containing every finite surviving
word-cylinder, with a bound uniform in the maximum permitted digit. -/
theorem surviving_grid_cover (K M m : Nat) (kp : 1≤K) (mp : 1≤M) :
    ∃ cells : List Int,
      ((cells.length:Nat):Rat)≤14*(K:Rat)^4*(7/8:Rat)^m+9*(7:Rat)^(2*m)*(K:Rat)^3 ∧
      ∀ w : List Nat, PairedWord M m w → ∀ t : Rat, 0≤t → t≤1 →
        ((K:Rat)^4*wordValue w t).floor∈cells := by
  let s := startCylinder
  refine ⟨leafForest K M m s++tailForest K M (2*m) s,?_,?_⟩
  · have l := leafForest_size K M m start_good
    have r := tailForest_size K M (2*m) start_good
    have z := surviving_mass_bound M m mp 1 0 (by grind) (by grind) (by grind)
    have init : cylinderLength 1 0=1 := by simp [cylinderLength] <;> grind
    rw [init,Rat.mul_one] at z
    have n := Rat.pow_nonneg (n := 4) (Rat.natCast_le_natCast.mpr (Nat.zero_le K))
    have a := Rat.mul_le_mul_of_nonneg_left z (by grind : 0≤14*(K:Rat)^4)
    change ((leafForest K M m s).length:Rat)≤14*(K:Rat)^4*survivingMass M m 1 0 at l
    change ((tailForest K M (2*m) s).length:Rat)*1≤_ at r
    rw [List.length_append,Rat.natCast_add]; grind only
  · intro w word t tl tr
    have r := cover_word word K start_good (by change 1≤K^2; exact Nat.pow_pos kp) (show UnitRat t from ⟨tl,tr⟩)
    have val (x : Rat) : cylinderValue startCylinder x=x := by simp [cylinderValue,startCylinder] <;> grind
    rwa [val] at r

#print axioms surviving_grid_cover
set_option exponentiation.threshold 10000

private theorem rat_pow_add' (a : Rat) (m n : Nat) : a^(m+n)=a^m*a^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ a n]; grind only

private theorem paired_decay (j : Nat) : ((2^j:Nat):Rat)*(7/8:Rat)^(8*j)≤1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ,Rat.natCast_mul,Nat.mul_succ,rat_pow_add']
    let v := ((2^j:Nat):Rat)*(7/8:Rat)^(8*j)
    have hp := Rat.pow_nonneg (n := 8*j) (by grind : (0:Rat)≤7/8)
    have vp : 0≤v := Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) hp
    have ratio : 2*(7/8:Rat)^8≤1 := by grind only
    have le := Rat.mul_le_mul_of_nonneg_left ratio vp
    calc _ = v*(2*(7/8:Rat)^8) := by dsimp [v]; grind only
         _ ≤ v*1 := le
         _ ≤ _ := by change v≤1 at ih; grind only

private theorem grid_at_scale (M j : Nat) (mp : 1≤M) :
    let n := 2^j
    ∃ cells : List Int, cells.length≤23*n^255 ∧
      ∀ w : List Nat, PairedWord M (8*j) w → ∀ t : Rat, 0≤t → t≤1 →
        (((n^256:Nat):Rat)*wordValue w t).floor∈cells := by
  let n := 2^j; let K := n^64
  have np : 1≤n := Nat.pow_pos (by decide)
  have kp : 1≤K := Nat.pow_pos np
  obtain ⟨cells,size,hits⟩ := surviving_grid_cover K M (8*j) kp mp
  have id : K^4=n^256 := by dsimp [K]; rw [←Nat.pow_mul]
  have cast : (K:Rat)^4=((n^256:Nat):Rat) := by rw [←Rat.natCast_pow,id]
  have fac : ((n^256:Nat):Rat)=((n^255:Nat):Rat)*(n:Rat) := by rw [←Rat.natCast_mul,Nat.pow_succ]
  have dec := paired_decay j
  change (n:Rat)*(7/8:Rat)^(8*j)≤1 at dec
  have val := Rat.mul_le_mul_of_nonneg_left dec (Rat.natCast_le_natCast.mpr (Nat.zero_le (n^255)))
  have first : 14*(K:Rat)^4*(7/8:Rat)^(8*j)≤14*((n^255:Nat):Rat) := by rw [cast,fac]; grind only
  have t : 7^(2*(8*j))*K^3 ≤ n^255 := by
    have v := Nat.pow_le_pow_left (by decide : 7≤2^3) (2*(8*j))
    rw [←Nat.pow_mul 2 3,show 3*(2*(8*j))=j*48 by omega,Nat.pow_mul 2 j 48] at v
    have le := Nat.mul_le_mul_right (K^3) v
    have eq : n^48*K^3=n^240 := by change n^48*(n^64)^3=n^240; rw [←Nat.pow_mul n 64 3,←Nat.pow_add]
    exact Nat.le_trans le (by change n^48*K^3≤_; rw [eq]; exact Nat.pow_le_pow_right np (by decide))
  have tail := Rat.natCast_le_natCast.mpr t
  simp only [Rat.natCast_pow,Rat.natCast_mul] at tail
  refine ⟨cells,Rat.natCast_le_natCast.mp ?_,fun w hw t tl tu => cast ▸ hits w hw t tl tu⟩
  simp only [Rat.natCast_mul,Rat.natCast_pow] at first ⊢
  grind only

private theorem scale_bracket (k j : Nat) (kp : 1≤k) (eq : j=k.log2/512) :
    (2^j)^512≤k ∧ k<2^512*(2^j)^512 := by
  have f : j*512≤k.log2 := by omega
  have t : k.log2<512+j*512 := by omega
  constructor
  · rw [←Nat.pow_mul]; exact (Nat.le_log2 (by omega)).mp f
  · rw [←Nat.pow_mul,←Nat.pow_add]; exact (Nat.log2_lt (by omega)).mp t

private theorem projection_to_cell {d k : Nat} {j : Nat} (kp : 1≤k) (lo : (k:Int)^2<d) (hi : (d:Int)<((k:Int)+1)^2)
    (miss : ¬TwoOnes d) (f : FormTriple) (red : reducedTriple d f) {cells : List Int}
    (covers : ∀ w : List Nat, PairedWord (2*k) (8*j) w → ∀ t : Rat, 0≤t → t≤1 →
      ((((2^j)^256:Nat):Rat)*wordValue w t).floor∈cells) :
    ∃ label∈cells, ∃ v : Rat, (((((2^j)^256:Nat):Rat)*v).floor=label) ∧
      -(4*((8*j:Nat):Rat))≤(k:Rat)*(projectedRoot k f-v) ∧
       (k:Rat)*(projectedRoot k f-v)≤4*((8*j:Nat):Rat) := by
  obtain ⟨w,t,word,tl,tr,le,ge⟩ := missed_cylinder_approximation (by omega) lo hi miss (8*j) f red
  have ww : PairedWord (2*k) (8*j) w := by
    have id : (2*(k:Int)).toNat=2*k := by omega
    rwa [id] at word
  exact ⟨_,covers w ww t tl tr,_,rfl,by simpa only [Rat.intCast_natCast] using le,by simpa only [Rat.intCast_natCast] using ge⟩

private def gridFloor (N : Nat) (x : Rat) := ((N:Rat)*x).floor

private theorem same_cell_error {k j : Nat} {x y a b : Rat} (_kp : 1≤k) (small : k<2^512*(2^j)^512)
    (same : gridFloor ((2^j)^256) a=gridFloor ((2^j)^256) b)
    (left : Within ((k:Rat)*(x-a)) (4*((8*j:Nat):Rat)))
    (right : Within ((k:Rat)*(y-b)) (4*((8*j:Nat):Rat))) :
    Within ((k:Rat)*(x-y)) ((((2^512+64)*(2^j)^256:Nat):Rat)) := by
  let n := 2^j; let N := n^256
  have np : 1≤n := Nat.pow_pos (by decide)
  have Np : 1≤N := Nat.pow_pos np
  have jn : j≤N := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_self_pow (by decide) n)
  have eq : n^512=N*N := by dsimp [N]; rw [←Nat.pow_add]
  have kn : k≤2^512*N*N := by change k<2^512*n^512 at small; rw [eq] at small; grind only
  have kr : (0:Rat)≤k := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have pos : (0:Rat)<N := Rat.natCast_lt_natCast.mpr Np
  let a' := (N:Rat)*a; let b' := (N:Rat)*b
  change a'.floor=b'.floor at same
  have al := Rat.floor_le a'; have au := Rat.lt_floor_add_one a'
  have bl := Rat.floor_le b'; have bu := Rat.lt_floor_add_one b'
  rw [same] at al au
  simp only [Rat.intCast_add,Rat.intCast_one] at au bu
  have diff : Within ((k:Rat)*(a-b)) ((((2^512*N):Nat):Rat)) := by
    have r := Rat.natCast_le_natCast.mpr kn
    simp only [Rat.natCast_mul] at r ⊢
    have l := Rat.mul_le_mul_of_nonneg_left (by dsimp [a',b'] at *; grind only : -(1:Rat)≤(N:Rat)*(a-b)) kr
    have u := Rat.mul_le_mul_of_nonneg_left (by dsimp [a',b'] at *; grind only : (N:Rat)*(a-b)≤1) kr
    constructor <;> apply Rat.le_of_mul_le_mul_right (c := (N:Rat)) _ pos <;> grind only
  obtain ⟨ll,lr⟩ := left; obtain ⟨rl,rr⟩ := right; obtain ⟨l,r⟩ := diff
  have jr := Rat.natCast_le_natCast.mpr jn
  change Within ((k:Rat)*(x-y)) ((((2^512+64)*N:Nat):Rat))
  simp only [Rat.natCast_mul,Rat.natCast_add] at ll lr rl rr l r ⊢
  constructor <;> grind only


private theorem cover_keys {α : Type} [DecidableEq α] (xs : List α) :
    ∃ ys : List α, ys.Nodup ∧ xs⊆ys ∧ ys.length≤xs.length := by
  induction xs with
  | nil => exact ⟨[],by simp,fun _ h => h,by simp⟩
  | cons x xs ih =>
    obtain ⟨ys,nd,sub,le⟩ := ih
    by_cases inY : x∈ys
    · exact ⟨ys,nd,List.cons_subset.mpr ⟨inY,sub⟩,by simp; omega⟩
    · refine ⟨x::ys,List.nodup_cons.mpr ⟨inY,nd⟩,?_,by simp; omega⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sub ht)

private theorem state_list (d : Nat) : ∃ xs : List FormTriple, xs.Nodup ∧
    xs.length=reducedCount d ∧ ∀ x∈xs, reducedTriple d x := by
  let toForm (v : Nat × Nat) : FormTriple := (v.1,v.2,((d:Int)-(v.2:Int)^2)/(v.1:Int))
  refine ⟨(reducedPairs d).map toForm,?_,by simp [reducedCount],?_⟩
  · apply List.pairwise_map.mpr
    apply (reducedPairs_nodup d).imp
    intro a b ne e
    have l := congrArg Prod.fst e
    have r := congrArg (fun t : FormTriple => t.2.1) e
    dsimp [toForm] at l r
    exact ne (Prod.ext (by omega) (by omega))
  · intro f hf
    obtain ⟨⟨a,p⟩,mem,rfl⟩ := List.mem_map.mp hf
    obtain ⟨q,red⟩ := mem_reducedPairs.mp mem
    have eq : (d:Int)-(p:Int)^2=q*a := by have h := red.1; grind only
    have val : ((d:Int)-(p:Int)^2)/(a:Int)=q := by rw [eq,Int.mul_ediv_cancel _ (by have := red.2.1; omega)]
    simpa only [toForm,reducedTriple,val] using red

private theorem boxes_of_keys {α : Type} [DecidableEq α] (d H : Nat) (keys : List α) (key : FormTriple → α)
    (hit : ∀ x, reducedTriple d x → key x∈keys)
    (close : ∀ x y, reducedTriple d x → reducedTriple d y → key x=key y → coefficientsClose H x y) :
    ∃ bs : List (List FormTriple), bs.length≤keys.length ∧ CoefficientBoxes d H bs := by
  obtain ⟨xs,nd,len,red⟩ := state_list d
  obtain ⟨ys,yn,sub,le⟩ := cover_keys keys
  let bucket (a : α) := xs.filter fun x => decide (key x=a)
  let bs := ys.map bucket
  have distinct : bs.flatten.Nodup := by
    change (ys.flatMap bucket).Nodup
    apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => nd.filter _,yn.imp ?_⟩
    intro a b ne x hx y hy eq
    have p := of_decide_eq_true (List.mem_filter.mp hx).2
    have q := of_decide_eq_true (List.mem_filter.mp hy).2
    exact ne (p.symm.trans ((congrArg key eq).trans q))
  have members (x : FormTriple) : x∈bs.flatten ↔ x∈xs := by
    change x∈ys.flatMap bucket ↔ _
    constructor
    · intro h
      obtain ⟨_,_,inB⟩ := List.mem_flatMap.mp h
      exact (List.mem_filter.mp inB).1
    · intro h
      exact List.mem_flatMap.mpr ⟨key x,sub (hit x (red x h)),List.mem_filter.mpr ⟨h,by simp⟩⟩
  have perm := (List.perm_ext_iff_of_nodup distinct nd).mpr members
  refine ⟨bs,by simpa only [bs,List.length_map] using le,perm.length_eq.trans len,distinct,
    fun f hf => red f ((members f).mp hf),?_⟩
  intro b hb f hf g hg
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
  obtain ⟨f',ef⟩ := List.mem_filter.mp hf; obtain ⟨g',eg⟩ := List.mem_filter.mp hg
  exact close f g (red f f') (red g g') ((of_decide_eq_true ef).trans (of_decide_eq_true eg).symm)

private theorem scale_boxes {d k j : Nat} (kp : 1≤k) (lo : (k:Int)^2<d) (hi : (d:Int)<((k:Int)+1)^2)
    (miss : ¬TwoOnes d) (scale : k<2^512*(2^j)^512) :
    let n := 2^j
    let E := (2^512+64)*n^256
    ∃ bs : List (List FormTriple), bs.length≤(23*n^255)^2 ∧ CoefficientBoxes d (6*E+2) bs := by
  classical
  let n := 2^j; let N := n^256; let E := (2^512+64)*N
  obtain ⟨cells,size,covers⟩ := grid_at_scale (2*k) j (by omega)
  let Fits (f : FormTriple) (l : Int) := ∃ v : Rat, gridFloor N v=l ∧
    Within ((k:Rat)*(projectedRoot k f-v)) (4*((8*j:Nat):Rat))
  have ex (f : FormTriple) (r : reducedTriple d f) : ∃ l∈cells, Fits f l :=
    projection_to_cell kp lo hi miss f r covers
  let label (f : FormTriple) := if h : reducedTriple d f then Classical.choose (ex f h) else 0
  have fit (f : FormTriple) (h : reducedTriple d f) : label f∈cells ∧ Fits f (label f) := by
    simpa only [label,dif_pos h] using Classical.choose_spec (ex f h)
  let key (f : FormTriple) := (label f,label (transposeTriple f))
  have coord (a b : FormTriple) (ra : reducedTriple d a) (rb : reducedTriple d b) (e : label a=label b) :
      Within ((k:Rat)*(projectedRoot k a-projectedRoot k b)) (E:Rat) := by
    obtain ⟨v,vf,ve⟩ := (fit a ra).2; obtain ⟨u,uf,ue⟩ := (fit b rb).2
    exact same_cell_error kp scale (vf.trans (e.trans uf.symm)) ve ue
  obtain ⟨bs,count,ok⟩ := boxes_of_keys d (6*E+2) (cartRows cells cells) key (by
    intro x rx; exact cart_mem.mpr ⟨(fit x rx).1,(fit _ (transpose_reduced rx)).1⟩) (by
    intro x y rx ry eq
    apply coefficients_close_of_projections (by omega) lo hi rx ry E
    intro a b h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa only [Within,Rat.intCast_natCast] using coord _ _ rx ry (congrArg Prod.fst eq)
    · simpa only [Within,Rat.intCast_natCast] using coord _ _ (transpose_reduced rx) (transpose_reduced ry) (congrArg Prod.snd eq))
  rw [cart_len] at count
  exact ⟨bs,Nat.le_trans count (by simpa only [Nat.pow_two] using Nat.mul_le_mul size size),ok⟩

private theorem cross_powers {a b c : Nat} (i j : Nat) (h : a≤b^i) (l : b^j≤c) : a^j≤c^i := by
  have x := Nat.pow_le_pow_left h j
  have y := Nat.pow_le_pow_left l i
  rw [←Nat.pow_mul b i j,Nat.mul_comm i j,Nat.pow_mul] at x
  exact Nat.le_trans x y

/-- A uniform coefficient cover for every sufficiently large missed
discriminant. Only the congruence classes are needed in this construction. -/
private theorem cover_at_512 : CoverAt 512 := by
  let c := 6*(2^512+64)+2
  refine ⟨c^4,(2^5120+1)^2,?_⟩
  intro d large _sf fund miss
  let k := d.sqrt
  have kl : k^2≤d := by simpa only [k,Nat.pow_two] using Nat.sqrt_le d
  have ku : d<(k+1)^2 := by simpa only [k,Nat.pow_two] using Nat.lt_succ_sqrt d
  have kb : 2^5120≤k := by
    by_cases good : 2^5120≤k
    · exact good
    · have h := Nat.pow_le_pow_left (by omega : k+1≤2^5120+1) 2
      omega
  have lp : k^2<d := by
    have s : (k:Int)^2%4=0 ∨ (k:Int)^2%4=1 := by
      have h := Int.mul_emod (k:Int) k 4; rw [show (k:Int)*k=(k:Int)^2 by grind only] at h
      have cases : (k:Int)%4=0 ∨ (k:Int)%4=1 ∨ (k:Int)%4=2 ∨ (k:Int)%4=3 := by omega
      rcases cases with e|e|e|e <;> rw [e] at h <;> omega
    have cast : ((k^2:Nat):Int)=(k:Int)^2 := by simp
    omega
  let j := k.log2/512; let n := 2^j; let N := n^256; let E := (2^512+64)*N
  have kp : 1≤k := by have x : 0<(2:Nat)^5120 := Nat.pow_pos (by decide); omega
  have jl : 10≤j := by
    have h := (Nat.le_log2 (by omega : k≠0)).mpr kb
    dsimp only [j]; omega
  have nb : 529≤n := by
    have h := Nat.pow_le_pow_right (by decide : 1≤2) jl
    change 529≤2^j; exact Nat.le_trans (by decide : 529≤2^10) h
  obtain ⟨lower,upper⟩ := scale_bracket k j kp rfl
  obtain ⟨bs,bc,box⟩ := scale_boxes kp (by simpa using Int.ofNat_lt.mpr lp) (by simpa using Int.ofNat_lt.mpr ku) miss upper
  have npos : 1≤n := by omega
  have Npos : 1≤N := Nat.pow_pos npos
  have nd : n^1024≤d := by
    have h := Nat.pow_le_pow_left lower 2
    change (n^512)^2≤k^2 at h
    rw [←Nat.pow_mul] at h; exact Nat.le_trans h kl
  have Hcap : 6*E+2≤c*N := by
    dsimp only [E,c]
    have h := Nat.mul_le_mul_left 2 Npos
    grind only
  have Bcap : bs.length≤n^511 := by
    change bs.length≤(23*n^255)^2 at bc
    have bound := Nat.mul_le_mul_right (n^510) nb
    rw [Nat.mul_pow,←Nat.pow_mul] at bc
    change bs.length≤529*n^510 at bc
    rw [Nat.pow_succ']; exact Nat.le_trans bc (by grind only)
  refine ⟨6*E+2,bs,by omega,?_,?_,box⟩
  · have a := Nat.pow_le_pow_left Hcap 4
    rw [Nat.mul_pow] at a
    have n4 : N^4=n^1024 := by dsimp only [N]; rw [←Nat.pow_mul]
    rw [n4] at a; exact Nat.le_trans a (Nat.mul_le_mul_left _ nd)
  · exact cross_powers 511 1024 Bcap nd

theorem missed_coefficient_cover : MissedCoefficientCover := ⟨512,by decide,cover_at_512⟩

theorem missed_count_pow_8192 : ∃ D : Nat, ∀ d : Nat, D≤d → SquarefreeNat d →
    (d%4=2 ∨ d%4=3) → ¬TwoOnes d → (reducedCount d)^8192≤d^4095 :=
  missed_at_of_cover (by decide : 2≤512) cover_at_512

theorem statement_of_single_density (density : RootDensityAt 16384) : Statement :=
  statement_of_bounds_at (lower_at_of_root_density 4096 (by decide) density) missed_count_pow_8192

theorem missed_size_upper : MissedSizeUpper := missed_upper_of_coefficient_cover missed_coefficient_cover

/-- The analytic lower density is the only remaining hypothesis. -/
theorem statement_of_root_density (density : RootDensityLower) : Statement :=
  statement_of_root_density_and_cover density missed_coefficient_cover

#print axioms missed_coefficient_cover
#print axioms missed_count_pow_8192
#print axioms statement_of_single_density
#print axioms missed_size_upper
#print axioms statement_of_root_density

private theorem sampling_scale {d X : Nat} (dp : 0<d) (dx : d≤X) :
    ∃ T : Nat, 1≤T ∧ X≤d*T^2 ∧ d*T^2≤4*X := by
  let v := X/d
  let k := v.sqrt
  have vp : 1≤v := (Nat.le_div_iff_mul_le dp).mpr (by simpa using dx)
  have low : k^2≤v := by simpa [k,Nat.pow_two] using Nat.sqrt_le v
  have hi : v<(k+1)^2 := by simpa [k,Nat.pow_two] using Nat.lt_succ_sqrt v
  have kp : 1≤k := by
    by_cases z : k=0
    · rw [z] at hi; simp at hi; omega
    · omega
  have small := (Nat.le_div_iff_mul_le dp).mp low
  have big := (Nat.div_lt_iff_lt_mul dp).mp hi
  have p := Nat.pow_le_pow_left (by omega : k+1≤2*k) 2
  have u := Nat.mul_le_mul_left d p
  exact ⟨k+1,by omega,by grind only,by grind only⟩

private theorem rootTable_monotone {a b : Nat} (d : Nat) (le : a≤b) :
    (rootTable d a).length≤(rootTable d b).length := by
  have h : List.range (a+1)⊆List.range (b+1) := by intro x hx; apply List.mem_range.mpr; have := List.mem_range.mp hx; omega
  exact (rootTable_length_sum d a).symm ▸ (rootTable_length_sum d b).symm ▸
    weights_subset (fun x : Nat => (localRoots d x).length) List.nodup_range h

/-- A lower bound at an arbitrary scale X ≥ d may be transferred to a
square sampling scale, at the cost of doubling the input exponent. -/
theorem round_root_density_scale {d X m : Nat} (dp : 0<d) (dx : d≤X)
    (large : 4^(2*m)≤d) (density : X^(2*m)≤d*(rootTable d X).length^(2*m)) :
    ∃ T : Nat, 1≤T ∧ (d*T^2)^m≤d*(rootTable d (d*T^2)).length^m := by
  obtain ⟨T,tp,lo,hi⟩ := sampling_scale dp dx
  let Y := d*T^2; let S := (rootTable d Y).length
  have mono : (rootTable d X).length≤S := rootTable_monotone d lo
  have h : Y^(2*m)≤d^2*S^(2*m) := by
    calc Y^(2*m) ≤ (4*X)^(2*m) := Nat.pow_le_pow_left hi _
         _ = 4^(2*m)*X^(2*m) := Nat.mul_pow ..
         _ ≤ d*(d*(rootTable d X).length^(2*m)) := Nat.mul_le_mul large density
         _ ≤ d^2*S^(2*m) := by
           have := Nat.mul_le_mul_left (d^2) (Nat.pow_le_pow_left mono (2*m)); grind only
  refine ⟨T,tp,?_⟩
  change Y^m≤d*S^m
  by_cases ok : Y^m≤d*S^m
  · exact ok
  · have bad := Nat.pow_lt_pow_left (by omega : d*S^m<Y^m) (by decide : 2≠0)
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm m] at bad
    omega

#print axioms round_root_density_scale

/-- A single arbitrary scale for each sufficiently large fundamental discriminant. -/
def ArbitraryScaleDensity : Prop := ∃ D : Nat, ∀ d : Nat, D≤d →
  SquarefreeNat d → (d%4=2 ∨ d%4=3) → ∃ X : Nat, d≤X ∧
  X^32768≤d*(rootTable d X).length^32768

set_option exponentiation.threshold 40000 in
/-- The arbitrary-scale form of the sole remaining density estimate. -/
theorem statement_of_arbitrary_scale_density (density : ∃ D : Nat, ∀ d : Nat, D≤d →
    SquarefreeNat d → (d%4=2 ∨ d%4=3) → ∃ X : Nat, d≤X ∧
    X^32768≤d*(rootTable d X).length^32768) : Statement := by
  obtain ⟨D,lower⟩ := density
  apply statement_of_single_density
  refine ⟨max D (4^32768),fun d hd sf fund => ?_⟩
  obtain ⟨X,dx,l⟩ := lower d (Nat.le_trans (Nat.le_max_left ..) hd) sf fund
  have big : 4^(2*16384)≤d := Nat.le_trans (Nat.le_max_right ..) hd
  have dp : 0<d := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<4)) big
  exact round_root_density_scale dp dx big l

#print axioms statement_of_arbitrary_scale_density

/-- Summatory root counts with all square dilations included. -/
def squareLiftTotal (d X : Nat) : Nat :=
  ((List.range X.sqrt).map fun i => (rootTable d (X/(i+1)^2)).length).sum

private theorem reciprocal_square_step (X j : Nat) :
    X/(j+2)^2+X/(j+2) ≤ X/(j+1) := by
  let k := j+2
  have a := Nat.div_mul_le_self X (k^2)
  have b := Nat.div_mul_le_self X k
  have lower : X/k^2*k≤X/k := by
    apply (Nat.le_div_iff_mul_le (by dsimp [k]; omega)).mpr
    simpa [Nat.mul_assoc,Nat.pow_two] using a
  apply (Nat.le_div_iff_mul_le (by omega : 0<j+1)).mpr
  have small : X/k^2*(j+1)≤X/k := Nat.le_trans (Nat.mul_le_mul_left _ (by dsimp [k]; omega)) lower
  change (X/k^2+X/k)*(j+1)≤X
  have big : X/k*(j+1)+X/k≤X := by simpa [k,Nat.mul_succ] using b
  rw [Nat.add_mul]
  omega

private theorem reciprocal_square_tail (X m : Nat) :
    ((List.range m).map (fun i => X/(i+2)^2)).sum + X/(m+1) ≤ X := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
    have h := reciprocal_square_step X m
    change _ + X/(m+2) ≤ X
    omega

private theorem reciprocal_square_sum (X m : Nat) :
    ((List.range m).map (fun i => X/(i+1)^2)).sum ≤ 2*X := by
  cases m with
  | zero => simp
  | succ m =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons]
    have h := reciprocal_square_tail X m
    change X/1 + ((List.range m).map (fun i => X/(i+2)^2)).sum ≤ 2*X
    rw [Nat.div_one]
    have tail := Nat.le_trans (Nat.le_add_right _ _) h
    omega

private theorem weighted_list_bound (s t : Nat → Nat) (B e : Nat) (xs : List Nat)
    (each : ∀ x ∈ xs, B*s x≤t x+e) :
    B*(xs.map s).sum ≤ (xs.map t).sum + xs.length*e := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := each x List.mem_cons_self
    have tail := ih (fun i hi => each i (List.mem_cons_of_mem _ hi))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul]
    omega

/-- If every root count beyond d is at most Y/B, its square dilations
have total mass at most 2X/B plus an explicit finite-initial-range error. -/
theorem square_lift_upper {d B : Nat}
    (small : ∀ Y : Nat, d≤Y → B*(rootTable d Y).length≤Y) (X : Nat) :
    B*squareLiftTotal d X≤2*X+X.sqrt*(B*(rootTable d d).length) := by
  have step (i : Nat) : B*(rootTable d (X/(i+1)^2)).length≤X/(i+1)^2+B*(rootTable d d).length := by
    by_cases large : d≤X/(i+1)^2
    · have := small _ large; omega
    · have := Nat.mul_le_mul_left B (rootTable_monotone d (by omega : X/(i+1)^2≤d))
      exact Nat.le_trans this (Nat.le_add_left _ _)
  have h := weighted_list_bound (fun i => (rootTable d (X/(i+1)^2)).length)
    (fun i => X/(i+1)^2) B (B*(rootTable d d).length) (List.range X.sqrt) (fun i _ => step i)
  simp only [List.length_range] at h
  exact Nat.le_trans h (Nat.add_le_add_right (reciprocal_square_sum X X.sqrt) _)

/-- A fixed-d positive mean for the square lift yields an undilated
root count at any requested lower cutoff d. -/
theorem root_density_from_square_lift {d b : Nat}
    (lower : ∀ U : Nat, ∃ X : Nat, U≤X ∧ X≤b*squareLiftTotal d X) :
    ∃ Y : Nat, d≤Y ∧ Y≤(4*b)*(rootTable d Y).length := by
  classical
  apply Classical.byContradiction
  intro bad
  have small (Y : Nat) (dy : d≤Y) : (4*b)*(rootTable d Y).length≤Y := by
    apply Classical.byContradiction
    intro z
    exact bad ⟨Y,dy,by omega⟩
  let E := 4*b*(rootTable d d).length
  obtain ⟨X,hX,low⟩ := lower ((E+1)^2)
  have upper := square_lift_upper small X
  have m := Nat.mul_le_mul_left 4 low
  have sq : X.sqrt^2≤X := by simpa [Nat.pow_two] using Nat.sqrt_le X
  have hi := Nat.lt_succ_sqrt X
  have e : E+1≤X.sqrt := by
    by_cases ok : E+1≤X.sqrt
    · exact ok
    · have s := Nat.pow_le_pow_left (by omega : X.sqrt+1≤E+1) 2
      simp only [Nat.pow_two] at s hX
      change X<(X.sqrt+1)*(X.sqrt+1) at hi
      omega
  have right : X.sqrt*E≤X := Nat.le_trans (Nat.mul_le_mul_left _ (by omega : E≤X.sqrt)) (by simpa [Nat.pow_two] using sq)
  change 4*b*squareLiftTotal d X≤2*X+X.sqrt*E at upper
  rw [←Nat.mul_assoc] at m
  have pos : 0<X := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hX
  omega

#print axioms square_lift_upper
#print axioms root_density_from_square_lift

private theorem absorb_mean_constant {b C d m : Nat} (h : b^(2*m)≤C*d)
    (large : 4^(2*m)*C≤d) : (4*b)^m≤d := by
  have h' : ((4*b)^m)^2≤d^2 := by
    rw [←Nat.pow_mul,Nat.mul_comm m,Nat.mul_pow]
    calc 4^(2*m)*b^(2*m) ≤ 4^(2*m)*(C*d) := Nat.mul_le_mul_left _ h
         _ ≤ d^2 := by rw [←Nat.mul_assoc,Nat.pow_two]; exact Nat.mul_le_mul_right d large
  apply Classical.byContradiction
  intro ne
  have := Nat.pow_lt_pow_left (by omega : d<(4*b)^m) (by decide : 2≠0)
  omega

set_option exponentiation.threshold 70000 in
/-- A single uniform lower bound for the square-lift means suffices.
The scale and the denominator of each individual mean can depend on d. -/
theorem density_of_square_lift_means
    (means : ∃ C D : Nat, ∀ d : Nat, D≤d → SquarefreeNat d → (d%4=2 ∨ d%4=3) →
      ∃ b : Nat, b^65536≤C*d ∧ ∀ U : Nat, ∃ X : Nat, U≤X ∧ X≤b*squareLiftTotal d X) :
    ArbitraryScaleDensity := by
  obtain ⟨C,D,all⟩ := means
  refine ⟨max D (4^(2*32768)*C),fun d large sf fund => ?_⟩
  obtain ⟨b,bound,mean⟩ := all d (Nat.le_trans (Nat.le_max_left ..) large) sf fund
  obtain ⟨Y,dy,lower⟩ := root_density_from_square_lift mean
  have size := absorb_mean_constant (m := 32768) bound (Nat.le_trans (Nat.le_max_right ..) large)
  refine ⟨Y,dy,Nat.le_trans (Nat.pow_le_pow_left lower 32768) ?_⟩
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_right _ size

theorem statement_of_square_lift_means
    (means : ∃ C D : Nat, ∀ d : Nat, D≤d → SquarefreeNat d → (d%4=2 ∨ d%4=3) →
      ∃ b : Nat, b^65536≤C*d ∧ ∀ U : Nat, ∃ X : Nat, U≤X ∧ X≤b*squareLiftTotal d X) :
    Statement := statement_of_arbitrary_scale_density (density_of_square_lift_means means)

#print axioms density_of_square_lift_means
#print axioms statement_of_square_lift_means
end Erdos1148
