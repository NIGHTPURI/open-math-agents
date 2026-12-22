import OMAStatements.S_oeis_a308644
import Mathlib

/-!
# A divisor formula and a sieve for OEIS A308644

Zhi-Wei Sun's Conjecture 1, first sentence. Statement by @JeremyDevs.
Proof of the reduction by @NIGHTPURI. Both sieve estimates remain open.

For t = 9^i * 25^j ≤ n put m = n - t and U = 84*m + 5.
Call a prime inert if the Jacobi symbol with numerator -21 equals -1.

* `pair_iff` proves that the two quadratic summands represent m iff
  the squarefree part of U has no inert prime divisor. The proof
  realizes any square root of -21 modulo M with w²M = U by a short
  vector. Congruences force 7x² + 3y² = 2M after possibly halving it.
* `divisor_formula` counts the original quadruples. Twice a(n) is the
  sum over the shifts t of the sums of (-21|d) over d dividing U.
  Primitive oriented solutions correspond to roots of -21. Removing
  the common divisor accounts for every square divisor. A convolution
  identity converts the root counts to the character sum.
* `accounting` counts shifts only once each. Test inert primes p with
  5p² ≤ U for odd order in U. The surviving failures are precisely the
  products U = pq of two inert primes with p < q < 5p.

H1 asks for a surviving shift. H2 bounds the fraction of survivors
lost to those semiprimes. See #142996 for the earlier range split.
-/

namespace OMA.R_oeis_a308644_R2
open OMA.S_oeis_a308644

/-! ## The binary form and its congruences -/

theorem complete (c d : ℤ) :
    7*(6*c+1)^2 + 3*(14*d+1)^2 = 168*(c*(3*c+1)/2 + d*(7*d+1)/2) + 10 := by
  have hc : c*(3*c+1) % 2 = 0 := by
    rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with h0 | h1
    · rw [Int.mul_emod, h0]; simp
    · rw [Int.mul_emod, h1, show (3*c+1) % 2 = 0 by omega]; decide
  have hd : d*(7*d+1) % 2 = 0 := by
    rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with h0 | h1
    · rw [Int.mul_emod, h0]; simp
    · rw [Int.mul_emod, h1, show (7*d+1) % 2 = 0 by omega]; decide
  have hc' := Int.emod_add_mul_ediv (c*(3*c+1)) 2
  have hd' := Int.emod_add_mul_ediv (d*(7*d+1)) 2
  rw [hc] at hc'
  rw [hd] at hd'
  linear_combination -84 * hc' - 84 * hd'

lemma square_four (z : ℤ) : z^2 % 4 = 0 ∨ z^2 % 4 = 1 := by
  have h : z^2 % 4 = (z%4 * (z%4))%4 := by rw [sq];exact Int.mul_emod _ _ _
  have a : 0 ≤ z%4 := by omega
  have b : z%4 < 4 := by omega
  rw [h]
  interval_cases z%4 <;> decide

lemma six_sign (x : ℤ) (b : x^2 % 6 = 1) :
    ∃ c : ℤ, (6*c+1)^2=x^2 := by
  have h : x%6=1 ∨ x%6=5 := by
    rw [sq,Int.mul_emod] at b
    have l : 0 ≤ x%6 := by omega
    have u : x%6 < 6 := by omega
    interval_cases x%6 <;> first | decide | contradiction
  rcases h with h|h
  · exact ⟨x/6,by rw [show 6*(x/6)+1=x by omega]⟩
  · exact ⟨(-x)/6,by rw [show 6*((-x)/6)+1 = -x by omega,neg_sq]⟩

lemma fourteen_sign (y : ℤ) (b : y^2 % 14 = 1) :
    ∃ c : ℤ, (14*c+1)^2=y^2 := by
  have h : y%14=1 ∨ y%14=13 := by
    rw [sq,Int.mul_emod] at b
    have l : 0 ≤ y%14 := by omega
    have u : y%14 < 14 := by omega
    interval_cases y%14 <;> first | decide | contradiction
  rcases h with h|h
  · exact ⟨y/14,by rw [show 14*(y/14)+1=y by omega]⟩
  · exact ⟨(-y)/14,by rw [show 14*((-y)/14)+1 = -y by omega,neg_sq]⟩

/-- Reversing completion of squares needs no additional congruences. -/
theorem from_binary (m : ℕ) (x y : ℤ)
    (h : 7*x^2 + 3*y^2 = 2*(84*(m:ℤ)+5)) :
    ∃ c d : ℤ, c*(3*c+1)/2 + d*(7*d+1)/2 = m := by
  have h4 := square_four x
  have k4 := square_four y
  have hx : x^2 % 6 = 1 := by omega
  have hy : y^2 % 14 = 1 := by omega
  obtain ⟨c,hc⟩ := six_sign x hx
  obtain ⟨d,hd⟩ := fourteen_sign y hy
  refine ⟨c,d,?_⟩
  have g := complete c d
  rw [hc,hd] at g
  omega

lemma square_three (x : ℤ) : x^2 % 3 = 0 ∨ x^2 % 3 = 1 := by
  rw [sq,Int.mul_emod]
  have l : 0 ≤ x%3 := by omega
  have u : x%3 < 3 := by omega
  interval_cases x%3 <;> decide

lemma square_seven (x : ℤ) : x^2 % 7 = 0 ∨ x^2 % 7 = 1 ∨ x^2 % 7 = 2 ∨ x^2 % 7 = 4 := by
  rw [sq,Int.mul_emod]
  have l : 0 ≤ x%7 := by omega
  have u : x%7 < 7 := by omega
  interval_cases x%7 <;> decide

/-- A multiple in the range supplied by the square box has multiplier
two, possibly scaled by a factor of four. -/
lemma small_multiplier {m k x y : ℤ} (hk : 0 < k) (hb : k ≤ 10)
    (h : 7*x^2+3*y^2=k*(84*m+5)) : k=2 ∨ k=8 := by
  have h' : 7*x^2+3*y^2=84*(k*m)+5*k := h.trans (by ring)
  have a := square_three x
  have b := square_seven y
  have c := square_four x
  have d := square_four y
  omega

lemma half_even (x : ℤ) (h : x^2%4=0) : ∃ y : ℤ, x = 2*y := by
  have e : x^2%2=0 := by omega
  have eq : x^2%2=x%2 := by
    rw [sq,Int.mul_emod]
    rcases (show x%2=0 ∨ x%2=1 by omega) with g|g <;> rw [g] <;> decide
  exact ⟨x/2,by omega⟩

lemma small_difference {a : ℕ} (x y : Fin (a+1)) :
    ((x.val:ℤ)-y.val)^2 ≤ (a:ℤ)^2 := by
  have h := x.isLt
  have g := y.isLt
  have lo : 0 ≤ (a:ℤ) - x.val + y.val := by omega
  have hi : 0 ≤ (a:ℤ) + x.val - y.val := by omega
  nlinarith [mul_nonneg lo hi]

/-- Pigeonhole the square [0,⌊√M⌋]² by the linear congruence. -/
theorem box (M : ℕ) (hm : 0 < M) (r : ZMod M) :
    ∃ x y : ℤ, r * (x : ZMod M) = 3 * (y : ZMod M) ∧
      0 < 7*x^2+3*y^2 ∧ 7*x^2+3*y^2 ≤ 10*M := by
  have : NeZero M := ⟨hm.ne'⟩
  let a := Nat.sqrt M
  let f := fun t : Fin (a+1) × Fin (a+1) =>
    r * t.1.val - 3 * (t.2.val : ZMod M)
  have gt : Fintype.card (ZMod M) < Fintype.card (Fin (a+1) × Fin (a+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,←sq]
    exact Nat.lt_succ_sqrt' _
  obtain ⟨⟨u,v⟩,⟨p,q⟩,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f gt
  let x : ℤ := (u.val:ℤ)-p.val
  let y : ℤ := (v.val:ℤ)-q.val
  refine ⟨x,y,?_,?_,?_⟩
  · dsimp only [f] at eq
    dsimp only [x,y]
    push_cast
    linear_combination eq
  · by_cases h : x=0
    · have hy : y≠0 := by
        intro e
        dsimp [x] at h
        dsimp [y] at e
        exact ne (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
      nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x]
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg y]
  · have lt : (a:ℤ)^2 ≤ M := by
      exact_mod_cast (show a^2 ≤ M by rw [sq];exact Nat.sqrt_le _)
    have t : x^2 ≤ (a:ℤ)^2 := small_difference u p
    have u : y^2 ≤ (a:ℤ)^2 := small_difference v q
    omega

lemma inv_six {m M w : ℕ} (fac : w^2*M = 84*m+5) :
    6 * (14*(m:ZMod M)+1) = 1 := by
  have e := congrArg (fun n : ℕ => (n : ZMod M)) fac
  push_cast at e
  rw [ZMod.natCast_self,mul_zero] at e
  linear_combination -e

lemma norm_dvd {m M w : ℕ} (fac : w^2*M = 84*m+5)
    {r : ZMod M} (hr : r^2 = -21) {x y : ℤ} (rel : r * x = 3 * y) :
    (M:ℤ) ∣ 7*x^2+3*y^2 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
  push_cast
  have e : 3*(7*(x:ZMod M)^2+3*(y:ZMod M)^2) = 0 := by
    linear_combination (x:ZMod M)^2*hr - (r*x+3*y)*rel
  linear_combination 2*(14*m+1)*e - (7*(x:ZMod M)^2+3*y^2)*(inv_six fac)

/-- Realize each individual square root, retaining its congruence. -/
theorem binary_of_root {m M w : ℕ} (hm : 0 < M) (fac : w^2*M = 84*m+5)
    (r : ZMod M) (hr : r^2 = -21) :
    ∃ x y : ℤ, r * x = 3 * y ∧ 7*x^2+3*y^2 = 2*M := by
  obtain ⟨x,y,rel,pos,lt⟩ := box M hm r
  obtain ⟨k,hk⟩ := norm_dvd fac hr rel
  have l : (0:ℤ) < k := by
    by_contra! le
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg M) le
    omega
  have u : k ≤ 10 := by
    by_contra! le
    have := mul_lt_mul_of_pos_left le (show (0:ℤ)<M by exact_mod_cast hm)
    linarith
  have f : (w:ℤ)^2 * M = 84*(m:ℤ)+5 := by exact_mod_cast fac
  have h : 7*((w:ℤ)*x)^2+3*((w:ℤ)*y)^2=k*(84*(m:ℤ)+5) := by
    linear_combination (w:ℤ)^2*hk + k*f
  rcases small_multiplier l u h with rfl|rfl
  · exact ⟨x,y,rel,by linarith⟩
  have a := square_four x
  have b := square_four y
  have eq := hk.trans (mul_comm _ _)
  obtain ⟨i,rfl⟩ := half_even x (by omega)
  obtain ⟨j,rfl⟩ := half_even y (by omega)
  push_cast at rel
  refine ⟨i,j,?_,by linarith⟩
  linear_combination 3*(14*m+1)*rel - (r*i-3*j)*(inv_six fac)

lemma combine_roots {m n : ℕ} (h : m.Coprime n)
    (hm : IsSquare (-21 : ZMod m)) (hn : IsSquare (-21 : ZMod n)) :
    IsSquare (-21 : ZMod (m*n)) := by
  obtain ⟨x,hx⟩ := hm
  obtain ⟨y,hy⟩ := hn
  let e := ZMod.chineseRemainder h
  refine ⟨e.symm (x,y),e.injective ?_⟩
  rw [map_neg,map_ofNat,map_mul,e.apply_symm_apply]
  exact Prod.ext hx hy

/-- It suffices to check the prime divisors of the squarefree part. -/
theorem roots_of_split (M : ℕ) (hm : 0 < M) (sf : Squarefree M)
    (good : ∀ p : ℕ, p.Prime → p ∣ M → jacobiSym (-21) p ≠ -1) :
    IsSquare (-21 : ZMod M) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases u : M=1
    · subst M
      exact ⟨0,Subsingleton.elim _ _⟩
    obtain ⟨p,pp,dvd⟩ := Nat.exists_prime_and_dvd u
    obtain ⟨m,rfl⟩ := dvd
    obtain ⟨cop,_,sm⟩ := Nat.squarefree_mul_iff.mp sf
    have pos := Nat.pos_of_mul_pos_left hm
    have smaller := lt_mul_of_one_lt_left pos pp.one_lt
    apply combine_roots cop
    · have : Fact p.Prime := ⟨pp⟩
      have t : IsSquare (((-21:ℤ) : ZMod p)) :=
        Classical.not_not.mp (fun f => good p pp (dvd_mul_right _ _)
          (ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr f))
      push_cast at t
      exact t
    · apply ih m smaller pos sm
      intro q hq dq
      exact good q hq (dvd_mul_of_dvd_right dq p)

theorem from_prime_test (m M w : ℕ) (hm : 0 < M)
    (sf : Squarefree M) (fac : w^2*M = 84*m+5)
    (good : ∀ p : ℕ, p.Prime → p ∣ M → jacobiSym (-21) p ≠ -1) :
    ∃ c d : ℤ, c*(3*c+1)/2 + d*(7*d+1)/2 = m := by

  obtain ⟨r,hr⟩ := roots_of_split M hm sf good
  obtain ⟨x,y,_,eq⟩ := binary_of_root hm fac r (by rw [sq,← hr])
  have f : (w:ℤ)^2 * M = 84*(m:ℤ)+5 := by exact_mod_cast fac
  apply from_binary m (w*x) (w*y)
  linear_combination (w:ℤ)^2*eq + 2*f

/-- An inert prime cannot occur to odd order in this norm. -/
lemma cancel_inert {p N : ℕ} (hp : p.Prime) (inert : jacobiSym (-21) p = -1)
    (hn : ¬p ∣ N) (w : ℕ) (hw : 0 < w) (x y : ℤ)
    (eq : x^2+21*y^2 = (p:ℤ)*N*w^2) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have nz : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  induction w using Nat.strong_induction_on generalizing x y with
  | h w ih =>
    have hd : (p:ℤ) ∣ x^2 - (-21)*y^2 := by
      refine ⟨(N:ℤ)*w^2,?_⟩
      linear_combination eq
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := jacobiSym.prime_dvd_of_eq_neg_one inert hd
    have sub : (p:ℤ)*(u^2+21*v^2) = (N:ℤ)*w^2 := by
      apply mul_left_cancel₀ nz
      linear_combination eq
    have div : p ∣ N*w^2 := by
      apply Int.natCast_dvd_natCast.mp
      push_cast
      exact ⟨_,sub.symm⟩
    obtain ⟨t,rfl⟩ := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp div).resolve_left hn)
    have ht := Nat.pos_of_mul_pos_left hw
    apply ih t (lt_mul_of_one_lt_left ht hp.one_lt) ht u v
    apply mul_left_cancel₀ nz
    push_cast at sub
    linear_combination sub

/-- Exact local-to-global criterion, including necessity when a square
factor shares primes with the squarefree part. -/
theorem pair_iff (m M w : ℕ) (hm : 0 < M) (sf : Squarefree M) (fac : w^2*M = 84*m+5) :
    (∃ c d : ℤ, c*(3*c+1)/2 + d*(7*d+1)/2 = m) ↔
    (∀ p : ℕ, p.Prime → p ∣ M → jacobiSym (-21) p ≠ -1) := by
  refine ⟨?_,from_prime_test m M w hm sf fac⟩
  rintro ⟨c,d,h⟩ p pp ⟨s,rfl⟩ neg
  have nd : ¬p ∣ s := pp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul sf)
  have cop : Nat.Coprime 6 (84*m+5) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
    rw [show (84*m+5)%6 = 5 by omega]
    decide
  have dp : p ∣ 84*m+5 := by rw [← fac]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have small : ¬p ∣ 6 := pp.coprime_iff_not_dvd.mp (cop.symm.coprime_dvd_left dp)
  have pn : ¬p ∣ 6*s := by rw [pp.dvd_mul]; exact not_or.mpr ⟨small,nd⟩
  have hw : 0 < w := by
    by_contra! h0
    rw [show w=0 by omega] at fac
    simp at fac
  have g := complete c d
  rw [h] at g
  apply cancel_inert pp neg pn w hw (3*(14*d+1)) (6*c+1)
  have f : (w:ℤ)^2*(p*s : ℤ) = 84*(m:ℤ)+5 := by exact_mod_cast fac
  push_cast
  linear_combination 3*g - 6*f

/-! ## Counting primitive solutions -/

/-- A solution compatible with a square root cannot have a common factor.
Expand 3 times the norm around that root, then cancel just one copy of M. -/
lemma primitive_of_root {m M w : ℕ} (hm : 0 < M) (fac : w^2*M = 84*m+5)
    {r : ZMod M} (hr : r^2 = -21) {x y : ℤ} (rel : r * x = 3 * y)
    (eq : 7*x^2+3*y^2 = 2*M) : Int.gcd x y = 1 := by
  have : NeZero M := ⟨hm.ne'⟩
  let z := (r.val:ℤ)
  have iz : (z:ZMod M) = r := by simp [z]
  have hz : (M:ℤ) ∣ z^2+21 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [iz,hr,neg_add_cancel]
  have hy : (M:ℤ) ∣ 3*y - z*x := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [iz,rel,sub_self]
  obtain ⟨p,hp⟩ := hz
  obtain ⟨q,hq⟩ := hy
  have cert : x*(p*x+z*q)+y*(3*q) = 6 := by
    apply mul_left_cancel₀ (show (M:ℤ) ≠ 0 by exact_mod_cast hm.ne')
    linear_combination 3*eq - x^2*hp - (3*y+z*x)*hq
  let g := (Int.gcd x y : ℤ)
  have l : g ∣ x := Int.gcd_dvd_left _ _
  have d : g ∣ 6 := by
    rw [← cert]
    exact dvd_add (dvd_mul_of_dvd_left l _) (dvd_mul_of_dvd_left (Int.gcd_dvd_right x y) _)
  have f : (w:ℤ)^2*M = 84*(m:ℤ)+5 := by exact_mod_cast fac
  have t : 7*((w:ℤ)*x)^2+3*((w:ℤ)*y)^2 = 2*(84*(m:ℤ)+5) := by
    linear_combination (w:ℤ)^2*eq + 2*f
  have a := square_four (w*x)
  have b := square_four (w*y)
  have rem : ((w:ℤ)*x)^2%6 = 1 := by omega
  have d1 : g ∣ 1 := by
    have d2 : g ∣ ((w:ℤ)*x)^2 := dvd_pow (dvd_mul_of_dvd_right l _) (by decide)
    rw [← rem,Int.emod_def]
    exact dvd_sub d2 (dvd_mul_of_dvd_left d _)
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (show g ∣ ((1:ℕ):ℤ) by simpa using d1))

lemma solution_unit {m M w : ℕ} (fac : w^2*M = 84*m+5)
    {x y : ℤ} (g : Int.gcd x y = 1) (eq : 7*x^2+3*y^2 = 2*M) :
    IsUnit (x:ZMod M) := by
  obtain ⟨a,b,h⟩ := Int.isCoprime_iff_gcd_eq_one.mpr g
  have he := congrArg (fun z : ℤ => (z:ZMod M)) h
  have e := congrArg (fun z : ℤ => (z:ZMod M)) eq
  push_cast at he e
  rw [ZMod.natCast_self,mul_zero] at e
  let u : ZMod M := 2*(14*m+1)
  have hu : 3*u=1 := by dsimp [u];linear_combination inv_six fac
  have y2 : (y:ZMod M)^2 = -7*u*x^2 := by
    linear_combination u*e - (y:ZMod M)^2*hu
  let z : ZMod M := (a^2-7*u*b^2)*x+2*a*b*y
  have e1 : (x:ZMod M)*z = 1 := by
    dsimp only [z]
    linear_combination (a*x+b*y+1)*he - (b:ZMod M)^2*y2
  exact ⟨⟨_,z,e1,(mul_comm _ _).trans e1⟩,rfl⟩

theorem root_of_primitive {m M w : ℕ} (fac : w^2*M = 84*m+5)
    {x y : ℤ} (g : Int.gcd x y = 1) (eq : 7*x^2+3*y^2 = 2*M) :
    ∃! r : ZMod M, r^2 = -21 ∧ r*x = 3*y := by
  have u := solution_unit fac g eq
  obtain ⟨i,t⟩ := u.exists_right_inv
  let r : ZMod M := 3*y*i
  have rel : r*x = 3*y := by dsimp [r];linear_combination 3*(y:ZMod M)*t
  have e := congrArg (fun z : ℤ => (z:ZMod M)) eq
  push_cast at e
  rw [ZMod.natCast_self,mul_zero] at e
  refine ⟨r,⟨?_,rel⟩,fun s hs => u.mul_right_cancel (hs.2.trans rel.symm)⟩
  apply (u.pow 2).mul_right_cancel
  linear_combination 3*e + (r*x+3*y)*rel

/-- The determinant is divisible by the modulus. The sharp norm
bound forces the determinant to vanish, so orientation removes the only tie. -/
lemma oriented_unique {m M w : ℕ} (hm : 0 < M) (fac : w^2*M = 84*m+5)
    {r : ZMod M} {x y a b : ℤ} (hx : 0 < x) (ha : 0 < a)
    (rel : r*x = 3*y) (rel' : r*a = 3*b) (eq : 7*x^2+3*y^2 = 2*M)
    (eq' : 7*a^2+3*b^2 = 2*M) : x=a ∧ y=b := by
  have d : (M:ℤ) ∣ x*b-a*y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    have t : 3*((x:ZMod M)*b-a*y)=0 := by
      linear_combination (a:ZMod M)*rel - (x:ZMod M)*rel'
    linear_combination 2*(14*m+1)*t - ((x:ZMod M)*b-a*y)*(inv_six fac)
  have h : 21*(x*b-a*y)^2 + (7*x*a+3*y*b)^2 = 4*(M:ℤ)^2 := by
    linear_combination (7*a^2+3*b^2)*eq + 2*(M:ℤ)*eq'
  obtain ⟨k,hk⟩ := d
  have hm' : 0 < (M:ℤ) := by exact_mod_cast hm
  have det : x*b-a*y = 0 := by
    by_cases hz : k=0
    · rw [hk,hz,mul_zero]
    have t : 1 ≤ k^2 := sq_pos_of_ne_zero hz
    rw [hk,mul_pow] at h
    nlinarith [mul_le_mul_of_nonneg_left t (sq_nonneg (M:ℤ)),sq_pos_of_pos hm',
      sq_nonneg (7*x*a+3*y*b)]
  have z : (M:ℤ)*(x^2-a^2)=0 := by
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination a^2*eq - x^2*eq' + 3*(x*b+a*y)*det
  have xeq : x=a := by
    have t := (mul_eq_zero.mp z).resolve_left hm'.ne'
    nlinarith
  subst a
  exact ⟨rfl,mul_left_cancel₀ hx.ne' (sub_eq_zero.mp det).symm⟩

/- The two summands are counted by the square roots of -21 across
all square quotients. Each primitive oriented solution corresponds to
one root. Restoring the common divisor and the signs gives the factor 2. -/
set_option maxHeartbeats 1000000 in
theorem twice_pair_card (m : ℕ) :
    let U := 84*m+5
    2*{q : ℤ × ℤ | q.1*(3*q.1+1)/2 + q.2*(7*q.2+1)/2 = m}.ncard =
      ∑ w ∈ U.divisors.filter (fun w => w^2 ∣ U), {r : ZMod (U/w^2) | r^2 = -21}.ncard := by
  let oriented (U : ℕ) : Set (ℤ × ℤ) :=
    {q | 0 < q.1 ∧ 7*q.1^2+3*q.2^2 = 2*U}
  let primitive (U : ℕ) : Set (ℤ × ℤ) :=
    {q | q ∈ oriented U ∧ Int.gcd q.1 q.2 = 1}
  let roots (U : ℕ) : Set (ZMod U) := {r | r^2 = -21}

  -- First fix the common divisor and count primitive solutions.
  have primitive_card {m M w : ℕ} (hm : 0 < M) (fac : w^2*M = 84*m+5) :
      (primitive M).ncard = (roots M).ncard := by
    have h : ∀ p : ↥(primitive M), ∃! r : ZMod M, r^2 = -21 ∧ r*p.val.1 = 3*p.val.2 :=
      fun p => root_of_primitive fac p.property.2 p.property.1.2
    choose r hr using fun p => (h p).exists
    let f := fun p : ↥(primitive M) => (⟨r p,(hr p).1⟩ : ↥(roots M))
    have inj : Function.Injective f := by
      intro p q eq
      have same : r p = r q := congrArg Subtype.val eq
      have rel := (hr p).2
      rw [same] at rel
      have g := oriented_unique hm fac p.property.1.1 q.property.1.1 rel (hr q).2
        p.property.1.2 q.property.1.2
      exact Subtype.ext (Prod.ext g.1 g.2)
    have sur : Function.Surjective f := by
      rintro ⟨z,hz⟩
      obtain ⟨x,y,rel,eq⟩ := binary_of_root hm fac z hz
      have pos : x ≠ 0 := by
        intro bad
        have f : (w:ℤ)^2*M = 84*(m:ℤ)+5 := by exact_mod_cast fac
        have g : 7*((w:ℤ)*x)^2+3*((w:ℤ)*y)^2 = 2*(84*(m:ℤ)+5) := by
          linear_combination (w:ℤ)^2*eq + 2*f
        rw [bad,mul_zero] at g
        omega
      have make (u v : ℤ) (hu : 0 < u) (re : z*u=3*v) (e : 7*u^2+3*v^2=2*M) :
          ∃ p, f p = ⟨z,hz⟩ := by
        let p : ↥(primitive M) := ⟨(u,v),⟨hu,e⟩,primitive_of_root hm fac hz re e⟩
        exact ⟨p,Subtype.ext ((h p).unique (hr p) ⟨hz,re⟩)⟩
      rcases lt_or_gt_of_ne pos with h|h
      · exact make (-x) (-y) (by omega) (by push_cast;linear_combination -rel) (by simpa using eq)
      exact make x y h rel eq
    rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  let squareDiv (U : ℕ) : Finset ℕ := U.divisors.filter fun w => w^2 ∣ U
  have square_info {w U : ℕ} (hw : w ∈ squareDiv U) :
      0 < w ∧ 0 < U / w^2 ∧ w^2*(U/w^2) = U := by
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hw
    obtain ⟨d,n⟩ := Nat.mem_divisors.mp h
    have f := Nat.mul_div_cancel' h'
    exact ⟨Nat.pos_of_dvd_of_pos d (Nat.pos_of_ne_zero n),
      Nat.pos_of_mul_pos_left (f.symm ▸ Nat.pos_of_ne_zero n : 0 < w^2*(U/w^2)),f⟩

  -- The square of the common divisor divides U, which is odd.
  have extract_scale {x y : ℤ} {U : ℕ} (hu : Odd U) (p : (x,y) ∈ oriented U) :
      ∃ w ∈ squareDiv U, ∃ a b : ℤ, (a,b) ∈ primitive (U/w^2) ∧ x = w*a ∧ y = w*b := by
    obtain ⟨hx,eq⟩ := (show 0 < x ∧ 7*x^2+3*y^2=2*U from p)
    let w := Int.gcd x y
    have hw : 0 < w := Int.gcd_pos_of_ne_zero_left _ hx.ne'
    have hp : (0:ℤ) < w := by exact_mod_cast hw
    obtain ⟨a,ha⟩ : (w:ℤ) ∣ x := Int.gcd_dvd_left x y
    obtain ⟨b,hb⟩ : (w:ℤ) ∣ y := Int.gcd_dvd_right x y
    have hg : Int.gcd a b = 1 := by
      have z : w = w * Int.gcd a b :=
        calc w = Int.gcd x y := rfl
             _ = w * Int.gcd a b := by rw [ha,hb,Int.gcd_mul_left,Int.natAbs_natCast]
      exact Nat.eq_of_mul_eq_mul_left hw (z.symm.trans (Nat.mul_one w).symm)
    rw [ha,hb] at eq
    have d : w^2 ∣ 2*U := by
      apply Int.natCast_dvd_natCast.mp
      push_cast
      refine ⟨7*a^2+3*b^2,?_⟩
      linear_combination -eq
    have h2 : ¬ 2 ∣ w := by
      intro bad
      have f : 4 ∣ 2*U := (pow_dvd_pow_of_dvd bad 2).trans d
      rw [Nat.odd_iff] at hu
      omega
    have cw : w.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    have d' : w^2 ∣ U := (cw.pow_left 2).dvd_of_dvd_mul_left d
    have m : w ∈ squareDiv U := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_pow_dvd (by decide) d',by rw [Nat.odd_iff] at hu;omega⟩,d'⟩
    have f : (w:ℤ)^2*((U/w^2:ℕ):ℤ) = U := by exact_mod_cast Nat.mul_div_cancel' d'
    refine ⟨w,m,a,b,⟨⟨?_,?_⟩,hg⟩,ha,hb⟩
    · rw [ha] at hx
      exact pos_of_mul_pos_right hx hp.le
    · apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
      linear_combination eq - 2*f
  have finite_oriented (U : ℕ) : (oriented U).Finite := by
    let a : ℤ := 2*U+1
    apply ((Set.finite_Icc (-a) a).prod (Set.finite_Icc (-a) a)).subset
    rintro ⟨x,y⟩ ⟨_,eq⟩
    change 7*x^2+3*y^2=2*(U:ℤ) at eq
    change (-a ≤ x ∧ x ≤ a) ∧ (-a ≤ y ∧ y ≤ a)
    have b (t : ℤ) : -t^2-1 ≤ t ∧ t ≤ t^2+1 := by
      constructor <;> nlinarith [sq_nonneg (2*t+1),sq_nonneg (2*t-1)]
    have := b x
    have h := b y
    have u := sq_nonneg x
    have v := sq_nonneg y
    unfold a
    omega

  -- Separate the solutions according to this common divisor.
  let Layers (U : ℕ) := Σ w : ↥(squareDiv U), ↥(primitive (U/w.val^2))
  let assemble {U : ℕ} (z : Layers U) : ↥(oriented U) :=
    ⟨(z.1.val*z.2.val.1,z.1.val*z.2.val.2),by
      obtain ⟨⟨w,hw⟩,⟨⟨x,y⟩,⟨hx,eq⟩,_⟩⟩ := z
      obtain ⟨hp,_,f⟩ := square_info hw
      have h : (w:ℤ)^2*((U/w^2:ℕ):ℤ)=U := by exact_mod_cast f
      change 0 < x at hx
      change 7*x^2+3*y^2=2*((U/w^2:ℕ):ℤ) at eq
      change 0 < (w:ℤ)*x ∧ 7*((w:ℤ)*x)^2+3*((w:ℤ)*y)^2 = 2*U
      exact ⟨by positivity,by linear_combination (w:ℤ)^2*eq + 2*h⟩⟩
  have assemble_bijective {U : ℕ} (hu : Odd U) :
      Function.Bijective (assemble (U:=U)) := by
    constructor
    · rintro ⟨⟨w,hw⟩,⟨⟨x,y⟩,h,g⟩⟩ ⟨⟨v,hv⟩,⟨⟨a,b⟩,h',g'⟩⟩ same
      have e : ((w:ℤ)*x,(w:ℤ)*y) = ((v:ℤ)*a,(v:ℤ)*b) := congrArg Subtype.val same
      obtain ⟨ex,ey⟩ := Prod.mk.inj e
      change Int.gcd x y = 1 at g
      change Int.gcd a b = 1 at g'
      have d : w = v := by
        have f := congrArg (fun z : ℤ × ℤ => Int.gcd z.1 z.2) e
        simpa only [Int.gcd_mul_left,Int.natAbs_natCast,g,g',mul_one] using f
      subst v
      have nz : (w:ℤ) ≠ 0 := by exact_mod_cast (square_info hw).1.ne'
      obtain rfl := mul_left_cancel₀ nz ex
      obtain rfl := mul_left_cancel₀ nz ey
      rfl
    · rintro ⟨⟨x,y⟩,p⟩
      obtain ⟨w,hw,a,b,g,rfl,rfl⟩ := extract_scale hu p
      exact ⟨⟨⟨w,hw⟩,⟨(a,b),g⟩⟩,rfl⟩
  have oriented_card (m : ℕ) :
      let U := 84*m+5
      (oriented U).ncard = ∑ w ∈ squareDiv U, (roots (U/w^2)).ncard := by
    intro U
    have hu : Odd U := Nat.odd_iff.mpr (by dsimp [U]; omega)
    have hfin (w : ↥(squareDiv U)) : Finite ↥(primitive (U/w.val^2)) :=
      ((finite_oriented _).subset (fun _ h => h.1 : primitive (U/w.val^2) ⊆ oriented _)).to_subtype
    rw [← Nat.card_coe_set_eq,← Nat.card_congr (Equiv.ofBijective _ (assemble_bijective hu))]
    unfold Layers
    rw [Nat.card_sigma,← Finset.sum_coe_sort (squareDiv U) (fun w => (roots (U/w^2)).ncard)]
    refine Finset.sum_congr rfl ?_
    intro w _
    obtain ⟨_,hp,eq⟩ := square_info w.property
    exact (Nat.card_coe_set_eq _).trans (primitive_card hp eq)
  let pairSet (m : ℕ) : Set (ℤ × ℤ) :=
    {q | q.1*(3*q.1+1)/2 + q.2*(7*q.2+1)/2 = m}

  -- The two signs of the second coordinate give the two orientations here.
  let signPair {m : ℕ} (p : ↥(pairSet m) × Bool) : ↥(oriented (84*m+5)) :=
    ⟨(|6*p.1.val.1+1|, if p.2 then 14*p.1.val.2+1 else -(14*p.1.val.2+1)), by
      obtain ⟨⟨⟨c,d⟩,q⟩,e⟩ := p
      change c*(3*c+1)/2 + d*(7*d+1)/2 = m at q
      have t := complete c d
      rw [q] at t
      change 0 < |6*c+1| ∧ 7*|6*c+1|^2 + 3*(if e then 14*d+1 else -(14*d+1))^2 =
        2*((84*m+5:ℕ):ℤ)
      have a : 6*c+1 ≠ 0 := by omega
      refine ⟨abs_pos.mpr a,?_⟩
      rw [sq_abs]
      push_cast
      split <;> linarith⟩
  have signs (m : ℕ) : Function.Bijective (signPair (m:=m)) := by
    constructor
    · rintro ⟨⟨⟨c,d⟩,h⟩,e⟩ ⟨⟨⟨a,b⟩,k⟩,f⟩ eq
      have t : (|6*c+1|, if e then 14*d+1 else -(14*d+1)) =
          (|6*a+1|, if f then 14*b+1 else -(14*b+1)) := congrArg Subtype.val eq
      obtain ⟨l,r⟩ := Prod.mk.inj t
      have ca : c=a := by rcases abs_eq_abs.mp l with he|he <;> omega
      have z : d=b ∧ e=f := by cases e <;> cases f <;> simp at r ⊢ <;> omega
      obtain ⟨rfl,rfl⟩ := z
      subst a
      rfl
    · rintro ⟨⟨x,y⟩,hx,e⟩
      change 0 < x at hx
      change 7*x^2+3*y^2=2*((84*m+5:ℕ):ℤ) at e
      push_cast at e
      have a := square_four x
      have b := square_four y
      obtain ⟨c,hc⟩ := six_sign x (by omega)
      obtain ⟨d,hd⟩ := fourteen_sign y (by omega)
      have good : (c,d) ∈ pairSet m := by
        have h := complete c d
        rw [hc,hd] at h
        change c*(3*c+1)/2 + d*(7*d+1)/2 = m
        omega
      have ab : |6*c+1| = x := (abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hc)).trans
        (abs_of_pos hx)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with r|r
      · exact ⟨(⟨(c,d),good⟩,true),Subtype.ext (Prod.ext ab r)⟩
      · exact ⟨(⟨(c,d),good⟩,false),Subtype.ext (Prod.ext ab (neg_eq_iff_eq_neg.mpr r))⟩
  have h := Nat.card_congr (Equiv.ofBijective _ (signs m))
  rw [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    Fintype.card_bool,mul_comm] at h
  exact h.trans (oriented_card m)

/-! ## Counting roots over prime powers -/

section

variable {p : ℕ}

lemma root_simple {z : ZMod p} (hp : p.Prime) (cop : p.Coprime 42)
    (hz : z^2 = -21) : 2*z ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have nz : (42 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 42 p).mp (hp.coprime_iff_not_dvd.mp cop)
  intro h
  apply nz
  linear_combination 2*hz-z*h

lemma unit_at_power (hp : p.Prime) {k : ℕ} (hk : 0 < k)
    (d : p ∣ p^k) (x : ZMod (p^k)) (h : ZMod.castHom d (ZMod p) x ≠ 0) :
    IsUnit x := by
  have : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have z : (x.val:ZMod p) ≠ 0 := by
    rw [ZMod.natCast_val]
    exact h
  have cop := hp.coprime_iff_not_dvd.mpr (mt (ZMod.natCast_eq_zero_iff x.val p).mpr z)
  have u := (ZMod.isUnit_iff_coprime _ _).mpr
    ((Nat.coprime_pow_right_iff hk x.val p).mpr cop.symm)
  simpa using u

lemma reduction_inj (hp : p.Prime) (cop : p.Coprime 42) {k : ℕ} (hk : 0 < k)
    (d : p ∣ p^k) (x y : ZMod (p^k)) (hx : x^2 = -21) (hy : y^2 = -21)
    (e : ZMod.castHom d (ZMod p) x = ZMod.castHom d (ZMod p) y) : x=y := by
  let f := ZMod.castHom d (ZMod p)
  have h : (f y)^2 = -21 := by rw [← map_pow,hy,map_neg,map_ofNat]
  have u : IsUnit (x+y) := by
    refine unit_at_power hp hk d _ ?_
    rw [map_add,e,← two_mul]
    exact root_simple hp cop h
  apply u.mul_left_cancel
  linear_combination hx - hy

lemma lift_root {p : ℕ} (hp : p.Prime) (cop : p.Coprime 42) (z : ZMod p)
    (hz : z^2 = -21) (k : ℕ) :
    ∃ a : ℤ, (a : ZMod p) = z ∧ (p:ℤ)^(k+1) ∣ a^2+21 := by
  have : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero =>
    have cast : ((z.val:ℤ) : ZMod p) = z := by simp
    refine ⟨z.val,cast,?_⟩
    rw [pow_one]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_add,Int.cast_pow,cast,hz]
    norm_num
  | succ k ih =>
    obtain ⟨a,ha,q,hq⟩ := ih
    let t : ℤ := ((-(q:ZMod p))/(2*z)).val
    have e : 2*z*(t:ZMod p) = -q := by
      dsimp [t]
      simp only [Int.cast_natCast,ZMod.natCast_zmod_val]
      exact mul_div_cancel₀ _ (root_simple hp cop hz)
    have d : (p:ℤ) ∣ q+2*a*t+(p:ℤ)^(k+1)*t^2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [ha,e,ZMod.natCast_self,zero_pow (by omega : k+1 ≠ 0)]
      ring
    refine ⟨a+(p:ℤ)^(k+1)*t,?_,?_⟩
    · push_cast
      rw [ha,ZMod.natCast_self,zero_pow (by omega : k+1 ≠ 0)]
      ring
    · rw [show (a+(p:ℤ)^(k+1)*t)^2+21 = (p:ℤ)^(k+1)*(q+2*a*t+(p:ℤ)^(k+1)*t^2)
        by linear_combination hq,pow_succ _ (k+1)]
      exact mul_dvd_mul_left _ d

/-- Reduction modulo p is bijective on square roots of -21 for all p ∤ 42. -/
theorem power_card {p : ℕ} (hp : p.Prime) (cop : p.Coprime 42) (k : ℕ) :
    ({r : ZMod (p^(k+1)) | r^2 = -21}).ncard = ({r : ZMod p | r^2 = -21}).ncard := by
  have d : p ∣ p^(k+1) := dvd_pow_self _ (by omega)
  let f := ZMod.castHom d (ZMod p)
  refine Set.ncard_congr (fun x _ => f x) ?_ ?_ ?_
  · intro x hx
    change (f x)^2 = -21
    rw [← map_pow,show x^2 = -21 from hx,map_neg,map_ofNat]
  · exact fun x y hx hy e => reduction_inj hp cop (by omega) d x y hx hy e
  · intro z hz
    obtain ⟨a,ha,h⟩ := lift_root hp cop z hz k
    have e : ((a^2+21:ℤ):ZMod (p^(k+1))) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      push_cast
      exact h
    push_cast at e
    exact ⟨a,eq_neg_of_add_eq_zero_left e,(map_intCast f a).trans ha⟩

lemma chi_sq {p : ℕ} (c : p.Coprime 42) :
    jacobiSym (-21) p ^ 2 = 1 := by
  have n : jacobiSym (-21) p ≠ 0 := by
    rw [Ne,jacobiSym.eq_zero_iff]
    have e : p.Coprime 21 := c.of_dvd_right (by decide)
    have f : Int.gcd (-21) (p:ℤ) = 1 := by
      rw [Int.gcd_eq_natAbs,Int.natAbs_natCast]
      exact e.symm
    exact fun bad => bad.2 f
  rcases jacobiSym.trichotomy (-21) p with h|h|h
  · contradiction
  · rw [h];decide
  · rw [h];decide

theorem prime_card {p : ℕ} (hp : p.Prime) (cop : p.Coprime 42) :
    (({r : ZMod p | r^2 = -21}).ncard:ℤ) = 1+jacobiSym (-21) p := by
  have : Fact p.Prime := ⟨hp⟩
  have q := chi_sq cop
  have test : (¬ IsSquare (-21 : ZMod p)) ↔ jacobiSym (-21) p = -1 := by
    simpa using (ZMod.nonsquare_iff_jacobiSym_eq_neg_one (a:=(-21:ℤ)) (p:=p)).symm
  by_cases h : jacobiSym (-21) p = -1
  · have emp : {r : ZMod p | r^2 = -21} = ∅ := by
      ext z
      exact iff_of_false (fun hz => test.mpr h ⟨z,by rw [← sq]; exact Eq.symm hz⟩) (by simp)
    rw [emp,h]
    simp
  · have one : jacobiSym (-21) p = 1 := by
      rcases jacobiSym.trichotomy (-21) p with t|t|t
      · rw [t] at q; contradiction
      · exact t
      · contradiction
    obtain ⟨z,hz⟩ := Classical.not_not.mp (mt test.mp h)
    have z2 : z^2 = -21 := by rw [sq,← hz]
    have ne : z ≠ -z := by
      intro bad
      exact root_simple hp cop z2 (by rw [two_mul];exact eq_neg_iff_add_eq_zero.mp bad)
    have both : {r : ZMod p | r^2 = -21} = {z,-z} := by
      ext u
      change u^2 = -21 ↔ u ∈ ({z,-z} : Set (ZMod p))
      rw [←z2,sq_eq_sq_iff_eq_or_eq_neg]
      simp
    rw [both,Set.ncard_pair ne,one]
    norm_num

theorem roots_mul {m n : ℕ} (cop : m.Coprime n) :
    ({r : ZMod (m*n) | r^2 = -21}).ncard = ({r : ZMod m | r^2 = -21}).ncard * ({r : ZMod n | r^2 = -21}).ncard := by
  let f := ZMod.chineseRemainder cop
  have h : ∀ z : ZMod (m*n), z ∈ {r : ZMod (m*n) | r^2 = -21} ↔ f z ∈ {r : ZMod m | r^2 = -21} ×ˢ {r : ZMod n | r^2 = -21} := by
    intro z
    change z^2 = -21 ↔ (f z).1^2 = -21 ∧ (f z).2^2 = -21
    rw [← f.injective.eq_iff,map_pow,map_neg,map_ofNat,Prod.ext_iff]
    rfl
  rw [← Set.ncard_prod]
  refine Set.ncard_congr (fun z _ => f z) (fun z => (h z).mp) (fun _ _ _ _ t => f.injective t) ?_
  intro p hp
  exact ⟨f.symm p,(h _).mpr (by simpa using hp),f.apply_symm_apply p⟩

lemma roots_one : ({r : ZMod 1 | r^2 = -21}).ncard = 1 := by
  have e : {r : ZMod 1 | r^2 = -21} = {0} := by
    ext x
    exact iff_of_true (Subsingleton.elim _ _) (Set.mem_singleton_iff.mpr (Subsingleton.elim _ _))
  rw [e,Set.ncard_singleton]

lemma square_product {m n : ℕ} (h : m.Coprime n) :
    IsSquare (m*n) ↔ IsSquare m ∧ IsSquare n := by
  refine ⟨fun e => ?_,fun ⟨a,b⟩ => a.mul b⟩
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp e
  have g : IsUnit (GCDMonoid.gcd m n) := by
    change IsUnit (m.gcd n)
    rw [h.gcd_eq_one]
    exact isUnit_one
  have g' : IsUnit (GCDMonoid.gcd n m) := by
    change IsUnit (n.gcd m)
    rw [h.symm.gcd_eq_one]
    exact isUnit_one
  exact ⟨(isSquare_iff_exists_sq _).mpr (exists_eq_pow_of_mul_eq_pow g hx),
    (isSquare_iff_exists_sq _).mpr (exists_eq_pow_of_mul_eq_pow g' ((mul_comm _ _).trans hx))⟩

end

/-! ## The two divisor sums -/

open Finset

lemma no_prime_square {p : ℕ} (hp : p.Prime) : ¬IsSquare p := by
  rintro ⟨a,e⟩
  have d : p ∣ a*a := e ▸ dvd_refl _
  have l : p ≤ a := Nat.le_of_dvd (by by_contra! zero; rw [show a=0 by omega] at e; exact hp.ne_zero e)
    ((hp.dvd_mul.mp d).elim id id)
  nlinarith [hp.one_lt]

lemma square_step {p : ℕ} (hp : p.Prime) (i : ℕ) :
    IsSquare (p^(i+2)) ↔ IsSquare (p^i) := by
  rw [pow_add]
  refine ⟨fun s => ?_,fun s => s.mul ⟨_,sq _⟩⟩
  obtain ⟨a,e⟩ := (isSquare_iff_exists_sq _).mp s
  have d : p ∣ a^2 := by rw [← e];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  obtain ⟨b,rfl⟩ := hp.dvd_of_dvd_pow d
  rw [mul_pow,mul_comm (p^i)] at e
  exact (isSquare_iff_exists_sq _).mpr ⟨b,mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) e⟩

lemma conv_on_pow (F G : ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (F*G) (p^k) = ∑ i ∈ range (k+1), F (p^i)*G (p^(k-i)) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => F i*G j),Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl ?_
  intro i hi
  rw [Nat.pow_div (Nat.le_of_lt_succ (mem_range.mp hi)) hp.pos]

lemma two_step (F G : ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime)
    (t : ∀ i, F (p^(i+2)) = F (p^i)) (k : ℕ) :
    (F*G) (p^(k+2)) = (F*G) (p^k) + F p*G (p^(k+1)) + F 1*G (p^(k+2)) := by
  rw [conv_on_pow F G hp, sum_range_succ', sum_range_succ',conv_on_pow F G hp]
  simp only [Nat.sub_zero,pow_zero,zero_add,pow_one,show k+2-1=k+1 by omega,
    Nat.add_sub_add_right,t]

set_option maxHeartbeats 1000000 in
/-- The doubled number of signed representations is a divisor sum.
The square indicator convolved with the root count equals the Jacobi
character convolved with the constant function 1 on numbers coprime to 42. -/
theorem jacobi_count (m : ℕ) :
    2*({q : ℤ × ℤ | q.1*(3*q.1+1)/2 + q.2*(7*q.2+1)/2 = m}.ncard:ℤ) =
      ∑ d ∈ (84*m+5).divisors, jacobiSym (-21) d := by
  let roots (U : ℕ) : Set (ZMod U) := {r | r^2 = -21}
  let squareDiv (U : ℕ) : Finset ℕ := U.divisors.filter fun w => w^2 ∣ U
  let onPos (f : ℕ → ℤ) : ArithmeticFunction ℤ :=
    ⟨fun n => if n=0 then 0 else f n,by simp⟩
  have onPos_apply (f : ℕ → ℤ) {n : ℕ} (h : n ≠ 0) : onPos f n = f n := if_neg h
  have onPos_mult (f : ℕ → ℤ) (one : f 1 = 1)
      (prod : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → m.Coprime n → f (m*n) = f m * f n) :
      (onPos f).IsMultiplicative := by
    constructor
    · rw [onPos_apply _ one_ne_zero,one]
    · intro m n cop
      by_cases a : m=0
      · simp [a]
      by_cases b : n=0
      · simp [b]
      rw [onPos_apply _ (mul_ne_zero a b),onPos_apply _ a,onPos_apply _ b,prod m n a b cop]

  -- The two convolutions are multiplicative.
  let rtF := onPos fun n => ((roots n).ncard:ℤ)
  let chiF := onPos (jacobiSym (-21))
  let allF := onPos fun _ => 1
  let sqF := onPos fun n => if IsSquare n then 1 else 0
  have lhs_mult : (sqF*rtF).IsMultiplicative := by
    apply ArithmeticFunction.IsMultiplicative.mul
    · apply onPos_mult
      · simp
      intro a b _ _ c
      simp only [square_product c]
      split_ifs <;> simp_all
    · apply onPos_mult
      · dsimp only [roots];rw [roots_one,Nat.cast_one]
      intro a b _ _ c
      dsimp only [roots]
      rw [roots_mul c,Nat.cast_mul]
  have rhs_mult : (chiF*allF).IsMultiplicative := by
    apply ArithmeticFunction.IsMultiplicative.mul
    · exact onPos_mult _ (jacobiSym.one_right _) (fun _ _ hm hn _ => jacobiSym.mul_right' _ hm hn)
    · exact onPos_mult _ rfl (fun _ _ _ _ _ => by simp)
  have sq_step {p : ℕ} (hp : p.Prime) (n : ℕ) : sqF (p^(n+2)) = sqF (p^n) := by
    simp only [sqF,onPos_apply _ (pow_ne_zero _ hp.ne_zero),square_step hp]
  have chi_step {p : ℕ} (hp : p.Prime) (cop : p.Coprime 42) (n : ℕ) :
      chiF (p^(n+2)) = chiF (p^n) := by
    simp only [chiF,onPos_apply _ (pow_ne_zero _ hp.ne_zero),jacobiSym.pow_right]
    rw [pow_add,chi_sq cop,mul_one]
  have rt_power {p : ℕ} (hp : p.Prime) (c : p.Coprime 42) (k : ℕ) :
      rtF (p^(k+1)) = 1+jacobiSym (-21) p := by
    dsimp only [rtF,roots]
    rw [onPos_apply _ (pow_ne_zero _ hp.ne_zero),power_card hp c,prime_card hp c]

  -- Both sides have the same two-step recurrence at a prime.
  have local_identity {p : ℕ} (hp : p.Prime) (c : p.Coprime 42) (k : ℕ) :
      (sqF*rtF) (p^k) = (chiF*allF) (p^k) := by
    have z : sqF p = 0 := by simp [sqF,onPos_apply _ hp.ne_zero,no_prime_square hp]
    have a : sqF 1 = 1 := by simp [sqF,onPos_apply]
    have b : chiF 1 = 1 := by simp [chiF,onPos_apply,jacobiSym.one_right]
    have h : chiF p = jacobiSym (-21) p := onPos_apply _ hp.ne_zero
    have g (i : ℕ) : allF (p^i) = 1 := onPos_apply _ (pow_ne_zero _ hp.ne_zero)
    induction k using Nat.twoStepInduction with
    | zero => rw [pow_zero,lhs_mult.map_one,rhs_mult.map_one]
    | one =>
      have e := rt_power hp c 0
      rw [pow_one] at e
      have u := g 0
      have v := g 1
      rw [pow_zero] at u
      rw [pow_one] at v
      rw [conv_on_pow _ _ hp,conv_on_pow _ _ hp]
      rw [sum_range_succ,sum_range_one,sum_range_succ,sum_range_one]
      simp [a,b,h,e,u,v,z]
    | more n ih _ =>
      rw [two_step _ _ hp (sq_step hp),two_step _ _ hp (chi_step hp c),ih,a,b,h,z,
        rt_power hp c (n+1),g,g]
      ring
  have global_identity (U : ℕ) (c : U.Coprime 42) :
      (sqF*rtF) U = (chiF*allF) U := by
    induction U using Nat.recOnPrimeCoprime with
    | zero => simp
    | prime_pow p k hp =>
      by_cases h : k=0
      · rw [h,pow_zero,lhs_mult.map_one,rhs_mult.map_one]
      exact local_identity hp (c.of_dvd_left (dvd_pow_self _ h)) k
    | coprime a b _ _ cab l r =>
      rw [lhs_mult.map_mul_of_coprime cab,rhs_mult.map_mul_of_coprime cab,
        l (c.of_dvd_left (dvd_mul_right _ _)),r (c.of_dvd_left (dvd_mul_left _ _))]
  have conv_on_divisors (f g : ℕ → ℤ) (U : ℕ) :
      (onPos f * onPos g) U = ∑ x ∈ U.divisors, f x * g (U/x) := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun i j => onPos f i * onPos g j)]
    refine sum_congr rfl ?_
    intro x hx
    obtain ⟨d,u⟩ := Nat.mem_divisors.mp hx
    have hp := Nat.pos_of_ne_zero u
    have xp := Nat.pos_of_dvd_of_pos d hp
    have yp := Nat.div_pos (Nat.le_of_dvd hp d) xp
    rw [onPos_apply _ xp.ne',onPos_apply _ yp.ne']

  -- Replace square divisors d with their positive square roots w.
  have squares_sum (U : ℕ) :
      (sqF*rtF) U = ∑ w ∈ squareDiv U, ((roots (U/w^2)).ncard:ℤ) := by
    dsimp only [sqF,rtF]
    rw [conv_on_divisors]
    simp only [ite_mul,one_mul,zero_mul,← sum_filter]
    symm
    apply sum_nbij (fun w => w^2)
    · intro w hw
      obtain ⟨d,q⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨q,(Nat.mem_divisors.mp d).2⟩,⟨w,sq w⟩⟩
    · intro w _ v _ h
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) h
    · intro x hx
      obtain ⟨d,s⟩ := mem_filter.mp hx
      obtain ⟨w,rfl⟩ := (isSquare_iff_exists_sq _).mp s
      obtain ⟨q,u⟩ := Nat.mem_divisors.mp d
      exact ⟨w,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_pow_dvd (by decide) q,u⟩,q⟩,rfl⟩
    · intro w _
      rfl
  have c : (84*m+5).Coprime 42 := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,
      show (84*m+5)%42=5 by omega]
    decide
  have h : 2*{q : ℤ × ℤ | q.1*(3*q.1+1)/2 + q.2*(7*q.2+1)/2 = m}.ncard = ∑ w ∈ squareDiv (84*m+5),
      (roots ((84*m+5)/w^2)).ncard := twice_pair_card m
  have t := congrArg Nat.cast (α:=ℕ) (β:=ℤ) h
  push_cast at t
  rw [t,← squares_sum,global_identity _ c]
  dsimp only [chiF,allF]
  rw [conv_on_divisors]
  simp

/-- Finite support of the representation count as defined in the problem. -/
lemma finite_tuples (n : ℕ) :
    {t : ℕ × ℕ × ℤ × ℤ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  let L : ℤ := 168*n + 10
  apply (((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Icc (-L) L).prod (Set.finite_Icc (-L) L))))).subset
  rintro ⟨i,j,c,d⟩ h
  change P n i j c d at h
  unfold P at h
  let r : ℕ := 3^i*5^j
  have eq : 168*(r:ℤ)^2+7*(6*c+1)^2+3*(14*d+1)^2=L := by
    dsimp only [r,L]
    linear_combination 168*h + complete c d
  have base := sq_nonneg (r:ℤ)
  have left := sq_nonneg (6*c+1)
  have right := sq_nonneg (14*d+1)
  have hr : 0 < r := by dsimp only [r];positivity
  have nn : (r:ℤ)^2 ≤ (n:ℤ) := by dsimp only [L] at eq;omega
  have bound : r ≤ n := le_trans (by rw [sq]; exact Nat.le_mul_of_pos_right r hr)
    (show r^2 ≤ n by exact_mod_cast nn)
  have ai : i ≤ n := le_trans (Nat.lt_pow_self (a:=3) (n:=i) (by decide)).le
    ((Nat.le_mul_of_pos_right _ (show 0 < 5^j by positivity)).trans bound)
  have bj : j ≤ n := le_trans (Nat.lt_pow_self (a:=5) (n:=j) (by decide)).le
    ((Nat.le_mul_of_pos_left _ (show 0 < 3^i by positivity)).trans bound)
  change i ≤ n ∧ j ≤ n ∧ (-L ≤ c ∧ c ≤ L) ∧ (-L ≤ d ∧ d ≤ L)
  have lin (z : ℤ) : -z^2-1 ≤ z ∧ z ≤ z^2+1 := by
    constructor <;> nlinarith [sq_nonneg (2*z-1),sq_nonneg (2*z+1)]
  have x := lin (6*c+1)
  have y := lin (14*d+1)
  omega

/-- Exact formula for the problem's representation count. -/
theorem divisor_formula (n : ℕ) :
    2*(a n:ℤ) = ∑ u ∈ ((range (n+1)) ×ˢ (range (n+1))).filter
        (fun v => 9^v.1*25^v.2 ≤ n),
      ∑ d ∈ (84*(n-9^u.1*25^u.2)+5).divisors, jacobiSym (-21) d := by
  let pairSet (m : ℕ) := {q : ℤ × ℤ | q.1*(3*q.1+1)/2 + q.2*(7*q.2+1)/2 = m}

  let indices (n : ℕ) : Finset (ℕ × ℕ) :=
    ((range (n+1)) ×ˢ (range (n+1))).filter (fun u => 9^u.1*25^u.2 ≤ n)
  have indices_iff {n i j : ℕ} :
      (i,j) ∈ indices n ↔ 9^i*25^j ≤ n := by
    constructor
    · exact fun h => (mem_filter.mp h).2
    · intro h
      have l : i < 9^i := Nat.lt_pow_self (by decide)
      have r : j < 25^j := Nat.lt_pow_self (by decide)
      have hi := l.trans_le ((Nat.le_mul_of_pos_right _ (show 0 < 25^j by positivity)).trans h)
      have hj := r.trans_le ((Nat.le_mul_of_pos_left _ (show 0 < 9^i by positivity)).trans h)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,h⟩
  have collect {n i j : ℕ} {c d : ℤ} :
      P n i j c d ↔ (i,j) ∈ indices n ∧ (c,d) ∈ pairSet (n-9^i*25^j) := by
    have hit := complete c d
    have s : (3^i*5^j : ℕ)^2 = 9^i*25^j := by
      rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm i,Nat.mul_comm j,pow_mul,pow_mul]
      rfl
    have a := sq_nonneg (6*c+1)
    have b := sq_nonneg (14*d+1)
    rw [P,← Nat.cast_pow,s,indices_iff]
    change _ ↔ _ ∧ c*(3*c+1)/2+d*(7*d+1)/2 = ((n-9^i*25^j:ℕ):ℤ)
    omega

  -- Group all solutions by their two exponents.
  let Sums (n : ℕ) := Σ u : ↥(indices n), ↥(pairSet (n-9^u.val.1*25^u.val.2))
  let AllTuples (n : ℕ) :=
    ↥{t : ℕ × ℕ × ℤ × ℤ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  let joinTuples (n : ℕ) : Sums n ≃ AllTuples n := {
    toFun t := ⟨(t.1.val.1,t.1.val.2,t.2.val),collect.mpr ⟨t.1.property,t.2.property⟩⟩
    invFun t := ⟨⟨(t.val.1,t.val.2.1),(collect.mp t.property).1⟩,⟨t.val.2.2,(collect.mp t.property).2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have finite_pair (m : ℕ) : Finite ↥(pairSet m) := by
    have all : Finite (AllTuples (m+1)) := (finite_tuples _).to_subtype
    have sub (q : ↥(pairSet m)) : P (m+1) 0 0 q.val.1 q.val.2 := by
      apply collect.mpr
      constructor
      · exact indices_iff.mpr (by simp)
      simpa only [pow_zero,one_mul,Nat.add_sub_cancel] using q.property
    let f := fun q : ↥(pairSet m) => (⟨(0,0,q.val),sub q⟩ : AllTuples (m+1))
    exact Finite.of_injective f (fun _ _ h => Subtype.ext (congrArg (fun v => v.val.2.2) h))
  have count_by_shifts (n : ℕ) :
      a n = ∑ u ∈ indices n, (pairSet (n-9^u.1*25^u.2)).ncard := by
    have (u : ↥(indices n)) : Finite ↥(pairSet (n-9^u.val.1*25^u.val.2)) := finite_pair _
    unfold a
    rw [← Nat.card_coe_set_eq,← Nat.card_congr (joinTuples n)]
    unfold Sums
    rw [Nat.card_sigma]
    simp only [Nat.card_coe_set_eq]
    exact sum_coe_sort (indices n) (fun u => (pairSet (n-9^u.1*25^u.2)).ncard)
  rw [count_by_shifts,Nat.cast_sum,mul_sum]
  exact sum_congr rfl (fun _ _ => jacobi_count _)

/-! ## The remaining semiprimes -/

lemma part_symbol (m M w : ℕ) (hm : 0 < M) (fac : w^2*M = 84*m+5) :
    jacobiSym (-21) M = 1 := by
  have u : jacobiSym (-21) (84*m+5) = 1 := by
    rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega))]
    change jacobiSym (-21) ((84*m+5)%84) = 1
    rw [show (84*m+5)%84=5 by omega]
    norm_num
  have hw : w^2 ≠ 0 := by
    intro h
    rw [h,zero_mul] at fac
    omega
  rw [← fac,jacobiSym.mul_right' _ hw hm.ne',jacobiSym.pow_right] at u
  rcases jacobiSym.trichotomy (-21) w with h|h|h <;> rw [h] at u <;> norm_num at u
  all_goals exact u

/-- A bad prime in the squarefree part has a different bad partner. -/
theorem partner {m M w p : ℕ} (hm : 0 < M) (sf : Squarefree M)
    (fac : w^2*M = 84*m+5) (pp : p.Prime) (dp : p ∣ M)
    (neg : jacobiSym (-21) p = -1) :
    ∃ q : ℕ, q.Prime ∧ p ≠ q ∧ p*q ∣ M ∧ jacobiSym (-21) q = -1 := by
  obtain ⟨z,rfl⟩ := dp
  have h := part_symbol m _ w hm fac
  have hz := Nat.pos_of_mul_pos_left hm
  rw [jacobiSym.mul_right' _ pp.ne_zero hz.ne',neg] at h
  obtain ⟨q,pq,dq,nq⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one
    (show jacobiSym (-21) z = -1 by omega)
  refine ⟨q,pq,?_,mul_dvd_mul_left p dq,nq⟩
  rintro rfl
  exact pp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul sf) dq

/-- One need only test primes strictly below the square root of M. -/
theorem small_prime_iff (m M w : ℕ) (hm : 0 < M)
    (sf : Squarefree M) (fac : w^2*M = 84*m+5) :
    (∃ c d : ℤ, c*(3*c+1)/2 + d*(7*d+1)/2 = m) ↔
    (∀ p : ℕ, p.Prime → p ∣ M → p^2 < M → jacobiSym (-21) p ≠ -1) := by
  rw [pair_iff m M w hm sf fac]
  refine ⟨fun h p hp dp _ => h p hp dp,?_⟩
  intro test p pp dp neg
  obtain ⟨q,pq,ne,d,nq⟩ := partner hm sf fac pp dp neg
  have le := Nat.le_of_dvd hm d
  rcases lt_or_gt_of_ne ne with h|h
  · exact test p pp dp (by rw [sq];exact (Nat.mul_lt_mul_of_pos_left h pp.pos).trans_le le) neg
  · rw [Nat.mul_comm] at le
    exact test q pq (dvd_of_mul_left_dvd d)
      (by rw [sq];exact (Nat.mul_lt_mul_of_pos_left h pq.pos).trans_le le) nq

/-- Two prime divisors above the cutoff leave a cofactor smaller
than 5. The residue of U rules out 2, 3 and 4. -/
lemma no_cofactor {m p q : ℕ} (hp : 0 < p) (hpq : p < q)
    (d : p*q ∣ 84*m+5) (big : 84*m+5 < 5*p^2) :
    p*q = 84*m+5 ∧ q < 5*p := by
  obtain ⟨r,h⟩ := d
  have pos : 0 < p*q := Nat.mul_pos hp (hp.trans hpq)
  have low : p^2 ≤ p*q := by rw [sq];exact Nat.mul_le_mul_left _ hpq.le
  have small : r < 5 := by
    by_contra! hr
    have := Nat.mul_le_mul_left (p*q) hr
    omega
  have hr : r=1 := by
    interval_cases r <;> first | rfl | omega
  rw [hr,mul_one] at h
  refine ⟨h.symm, Nat.lt_of_mul_lt_mul_left (a:=p) ?_⟩
  rw [h] at big
  simpa only [show 5*p^2 = p*(5*p) by ring] using big

/-- Exact list of remaining obstructions after the small-prime sieve. -/
theorem balanced_of_failure (m : ℕ)
    (sieve : ∀ M w : ℕ, Squarefree M → w^2*M = 84*m+5 →
      ∀ p : ℕ, p.Prime → p ∣ M → 5*p^2 ≤ 84*m+5 → jacobiSym (-21) p ≠ -1)
    (fail : ¬∃ c d : ℤ, c*(3*c+1)/2 + d*(7*d+1)/2 = m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 5*p ∧
      jacobiSym (-21) p = -1 ∧ jacobiSym (-21) q = -1 ∧ p*q = 84*m+5 := by
  obtain ⟨M,w,hm,_,fac,sf⟩ := Nat.sq_mul_squarefree_of_pos
    (show 0 < 84*m+5 by omega)
  rw [pair_iff m M w hm sf fac] at fail
  push Not at fail
  obtain ⟨p,pp,dp,np⟩ := fail
  obtain ⟨q,pq,ne,d,nq⟩ := partner hm sf fac pp dp np
  have dq : q ∣ M := dvd_of_mul_left_dvd d
  have du : p*q ∣ 84*m+5 := by rw [←fac];exact dvd_mul_of_dvd_right d _
  have large := sieve M w sf fac
  rcases lt_or_gt_of_ne ne with h|h
  · have l : 84*m+5 < 5*p^2 := lt_of_not_ge (fun e => large p pp dp e np)
    obtain ⟨eq,ratio⟩ := no_cofactor pp.pos h du l
    exact ⟨p,q,pp,pq,h,ratio,np,nq,eq⟩
  · have l : 84*m+5 < 5*q^2 := lt_of_not_ge (fun e => large q pq dq e nq)
    rw [Nat.mul_comm] at du
    obtain ⟨eq,ratio⟩ := no_cofactor pq.pos h du l
    exact ⟨q,p,pq,pp,h,ratio,nq,np,eq⟩

/-- Conversely, each of these semiprimes passes the small-prime
test and fails to represent the remainder. -/
theorem balanced_converse (m p q : ℕ) (pp : p.Prime) (pq : q.Prime)
    (lt : p < q) (ub : q < 5*p) (neg : jacobiSym (-21) p = -1)
    (eq : p*q = 84*m+5) :
    (∀ M w : ℕ, Squarefree M → w^2*M = 84*m+5 →
      ∀ r : ℕ, r.Prime → r ∣ M → 5*r^2 ≤ 84*m+5 → jacobiSym (-21) r ≠ -1) ∧
      ¬∃ c d : ℤ, c*(3*c+1)/2 + d*(7*d+1)/2 = m := by
  constructor
  · intro M w _ fac r pr dr le _
    have d : r ∣ p*q := by rw [eq,← fac]; exact dvd_mul_of_dvd_right dr _
    have low : p ≤ r := by
      rcases pr.dvd_mul.mp d with h|h
      · exact (Nat.prime_dvd_prime_iff_eq pr pp).mp h |>.symm.le
      · exact lt.le.trans ((Nat.prime_dvd_prime_iff_eq pr pq).mp h).symm.le
    have bad : p*q < 5*p^2 := by
      rw [show 5*p^2 = p*(5*p) by ring]
      exact Nat.mul_lt_mul_of_pos_left ub pp.pos
    have u := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left low 2)
    omega
  · have sf : Squarefree (p*q) :=
      Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes pp pq).mpr lt.ne,
        pp.prime.squarefree,pq.prime.squarefree⟩
    have pos := Nat.mul_pos pp.pos pq.pos
    intro h
    exact (pair_iff m _ 1 pos sf (by simpa using eq)).mp h p pp (dvd_mul_right _ _) neg

lemma positive_of_shift (n t : ℕ) (ht : t ≤ n)
    (shift : ∃ i j : ℕ, t = 9^i*25^j)
    (hit : ∃ c d : ℤ, c*(3*c+1)/2 + d*(7*d+1)/2 = ((n-t:ℕ):ℤ)) :
    0 < a n := by
  obtain ⟨i,j,rfl⟩ := shift
  obtain ⟨c,d,h⟩ := hit
  apply (Set.ncard_pos (finite_tuples n)).mpr
  refine ⟨⟨i,j,c,d⟩,?_⟩
  change P n i j c d
  unfold P
  have sh : (3^i*5^j : ℕ)^2 = 9^i*25^j := by
    rw [mul_pow,← pow_mul,←pow_mul,Nat.mul_comm i,Nat.mul_comm j,pow_mul,pow_mul]
    rfl
  rw [← Nat.cast_pow,sh]
  rw [Nat.cast_sub ht] at h
  omega

open scoped Classical

/-- The sieve counts exactly the useful shifts plus the indicated
semiprime shifts. A shift enters the count only once. -/
theorem accounting (n : ℕ) :
    let U := fun t : ℕ => 84*(n-t)+5
    let shifts := (range (n+1)).filter fun t => ∃ i j : ℕ, t = 9^i*25^j
    let A := shifts.filter fun t =>
      ∀ M w : ℕ, Squarefree M → w^2*M = U t →
        ∀ p : ℕ, p.Prime → p ∣ M → 5*p^2 ≤ U t → jacobiSym (-21) p ≠ -1
    let B := shifts.filter fun t =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 5*p ∧
        jacobiSym (-21) p = -1 ∧ jacobiSym (-21) q = -1 ∧ p*q = U t
    let G := shifts.filter fun t =>
      ∃ c d : ℤ, c*(3*c+1)/2 + d*(7*d+1)/2 = ((n-t:ℕ):ℤ)
    G.card + B.card = A.card := by
  intro U shifts A B G
  have sub : B ⊆ A := by
    intro t ht
    obtain ⟨s,p,q,pp,pq,lt,ub,neg,_,eq⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨s,(balanced_converse (n-t) p q pp pq lt ub neg eq).1⟩
  have h : G = A \ B := by
    ext t
    constructor
    · intro ht
      obtain ⟨s,pair⟩ := mem_filter.mp ht
      apply mem_sdiff.mpr
      refine ⟨mem_filter.mpr ⟨s,?_⟩,?_⟩
      · intro M w sf fac p pp d _ neg
        have pos : 0 < M := by
          by_contra! h0
          rw [show M=0 by omega,mul_zero] at fac
          dsimp [U] at fac
          omega
        exact (pair_iff (n-t) M w pos sf fac).mp pair p pp d neg
      · intro hb
        obtain ⟨_,p,q,pp,pq,lt,ub,neg,_,eq⟩ := mem_filter.mp hb
        exact (balanced_converse (n-t) p q pp pq lt ub neg eq).2 pair
    · intro ht
      obtain ⟨ha,hb⟩ := mem_sdiff.mp ht
      obtain ⟨s,test⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨s,?_⟩
      by_contra none
      exact hb (mem_filter.mpr ⟨s,balanced_of_failure (n-t) test none⟩)
  rw [h,card_sdiff_add_card_eq_card sub]

/-! ## The two open estimates -/

/-- Every n admits a shift which survives the small-prime test.
No prime with 5*p^2 > U is tested. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ i j : ℕ, 9^i*25^j ≤ n ∧
    let u := 84*(n-9^i*25^j)+5
    ∀ M w : ℕ, Squarefree M → w^2*M = u →
      ∀ p : ℕ, p.Prime → p ∣ M → 5*p^2 ≤ u → jacobiSym (-21) p ≠ -1

/-- A quantitative upper bound on the contribution of products
of two distinct inert primes with ratio less than five. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    let U := fun t : ℕ => 84*(n-t)+5
    let shifts := (range (n+1)).filter fun t => ∃ i j : ℕ, t = 9^i*25^j
    let A := shifts.filter fun t =>
      ∀ M w : ℕ, Squarefree M → w^2*M = U t →
        ∀ p : ℕ, p.Prime → p ∣ M → 5*p^2 ≤ U t → jacobiSym (-21) p ≠ -1
    let B := shifts.filter fun t =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 5*p ∧
        jacobiSym (-21) p = -1 ∧ jacobiSym (-21) q = -1 ∧ p*q = U t
    5 * B.card ≤ 4 * A.card

/-- At least one fifth of the surviving shifts would work. -/
theorem yield_bound (h : H2) (n : ℕ) (hn : 0 < n) :
    let U := fun t : ℕ => 84*(n-t)+5
    let shifts := (range (n+1)).filter fun t => ∃ i j : ℕ, t = 9^i*25^j
    let A := shifts.filter fun t =>
      ∀ M w : ℕ, Squarefree M → w^2*M = U t →
        ∀ p : ℕ, p.Prime → p ∣ M → 5*p^2 ≤ U t → jacobiSym (-21) p ≠ -1
    let G := shifts.filter fun t =>
      ∃ c d : ℤ, c*(3*c+1)/2 + d*(7*d+1)/2 = ((n-t:ℕ):ℤ)
    A.card ≤ 5*G.card := by
  intro U shifts A G
  let B := shifts.filter fun t =>
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 5*p ∧
      jacobiSym (-21) p = -1 ∧ jacobiSym (-21) q = -1 ∧ p*q = U t
  have eq : G.card + B.card = A.card := accounting n
  have le : 5*B.card ≤ 4*A.card := h n hn
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308644.main := by
  intro sieve few n hn
  obtain ⟨i,j,ht,test⟩ := sieve n hn
  let U := fun t : ℕ => 84*(n-t)+5
  let shifts := (range (n+1)).filter fun t => ∃ i j : ℕ, t = 9^i*25^j
  let A := shifts.filter fun t =>
    ∀ M w : ℕ, Squarefree M → w^2*M = U t →
      ∀ p : ℕ, p.Prime → p ∣ M → 5*p^2 ≤ U t → jacobiSym (-21) p ≠ -1
  let G := shifts.filter fun t =>
    ∃ c d : ℤ, c*(3*c+1)/2 + d*(7*d+1)/2 = ((n-t:ℕ):ℤ)
  have ha : 0 < A.card := card_pos.mpr
    ⟨9^i*25^j,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le ht),i,j,rfl⟩,test⟩⟩
  have b : A.card ≤ 5*G.card := yield_bound few n hn
  obtain ⟨t,hg⟩ := card_pos.mp (show 0 < G.card by omega)
  obtain ⟨s,hit⟩ := mem_filter.mp hg
  obtain ⟨r,shift⟩ := mem_filter.mp s
  exact positive_of_shift n t (Nat.le_of_lt_succ (mem_range.mp r)) shift hit

end OMA.R_oeis_a308644_R2
