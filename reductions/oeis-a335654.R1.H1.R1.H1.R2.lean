import OMAReductions.R_oeis_a335654_R1_H1_R1
import Mathlib

/-!
OEIS A335654. The divisibility by eight problem in the absence of seven.
Credit: @NIGHTPURI

Call a divisor marked if it belongs to quadElems, and call a prime
inert if it is three modulo four. A box has three distinct positive
legs e, x, y and a diagonal w, all dividing m, with w² = e² + x² + y².
The four remaining assertions ask for gaps in the marked divisors.

The main new restrictions, proved without assuming any of the four
assertions, are as follows.

* If four and nine do not divide m, there must be TWO distinct inert
  prime divisors above three (two_inert). The proof handles arbitrary
  exponents, using the reduced numerator of w/e and scaling to the
  largest power of a putative sole such prime.
* If nine does not divide m, a box through six forces an inert prime
  above three on its diagonal and a distinct prime above three with
  square different from one modulo seven on a leg (distinct_primes).
* If three is the only inert prime, then 972 divides m, neither 13
  nor 25 divides m, and the half modulus has a box with diagonal 3^j
  for an odd j at least five (only_three). The key exclusions are
  the coindices 18 and 90. A coindex of a divisor e means m/e.

This uses the statement by @SudharsanAnimations, the reduction by
@perturbedmuffin (#146706) and the step by @green87945 (#215459).
Related work includes @lania980 on A335654, @Valdemar1703 on odd parts
and the factor 108 (#328978, #329186), and my support argument in
#333437. No unmerged change is imported.
-/

namespace OMA.R_oeis_a335654_R1_H1_R1_H1_R2
open OMA.S_oeis_a335654

/-- Just one factor of two and no factor nine. Two different inert
primes above three are required. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → 6 ∣ m → ¬ 4 ∣ m → ¬ 7 ∣ m → ¬ 9 ∣ m →
    (∃ p q : ℕ, (p.Prime ∧ 3 < p ∧ p ∣ m) ∧ (q.Prime ∧ 3 < q ∧ q ∣ m) ∧
      p ≠ q ∧ p % 4 = 3 ∧ q % 4 = 3) →
    (∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ m ∧ r ^ 2 % 7 ≠ 1) →
    1 ∈ quadElems m → (∀ e ∈ quadElems m, 10 * e < m) →
    ∃ e f : ℕ, e ∈ quadElems m ∧ f ∣ m ∧ f < e ∧ f ∉ quadElems m

/-- Two factors of two and no factor nine. The inert prime and the
prime with nontrivial square modulo seven are distinct. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → 12 ∣ m → ¬ 7 ∣ m → ¬ 8 ∣ m → ¬ 9 ∣ m →
    (∃ p q : ℕ, p.Prime ∧ 3 < p ∧ p ∣ m ∧ p % 4 = 3 ∧
      q.Prime ∧ 3 < q ∧ q ∣ m ∧ q ^ 2 % 7 ≠ 1 ∧ p ≠ q) →
    1 ∈ quadElems m → (∀ e ∈ quadElems m, 10 * e < m) →
    ∃ e f : ℕ, e ∈ quadElems m ∧ f ∣ m ∧ f < e ∧ f ∉ quadElems m

/-- With a factor nine and a further inert prime, all the prime
powers have to occur in the marked set. -/
def H3 : Prop :=
  ∀ m : ℕ, 0 < m → 18 ∣ m → ¬ 7 ∣ m → ¬ 8 ∣ m →
    (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ m ∧ p % 4 = 3) →
    (∀ p a : ℕ, p.Prime → p ^ a ∣ m → p ^ a ∈ quadElems m) →
    1 ∈ quadElems m → (∀ e ∈ quadElems m, 10 * e < m) →
    ∃ e f : ℕ, e ∈ quadElems m ∧ f ∣ m ∧ f < e ∧ f ∉ quadElems m

/-- When three is the only inert prime there is a box for the half
modulus with diagonal an odd power of three of exponent at least five.
None of its legs are divisible by three. -/
def H4 : Prop :=
  ∀ m : ℕ, 0 < m → 972 ∣ m → ¬ 8 ∣ m → ¬ 13 ∣ m → ¬ 25 ∣ m →
    (∀ q : ℕ, q.Prime → 3 < q → q ∣ m → q % 4 ≠ 3) →
    (∃ j a b c : ℕ, 5 ≤ j ∧ j % 2 = 1 ∧ 2 * 3 ^ j ∣ m ∧
      2 * a ∣ m ∧ 2 * b ∣ m ∧ 2 * c ∣ m ∧ ¬ 3 ∣ a ∧ ¬ 3 ∣ b ∧ ¬ 3 ∣ c ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (3 ^ j) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) →
    1 ∈ quadElems m → (∀ e ∈ quadElems m, 10 * e < m) →
    ∃ e f : ℕ, e ∈ quadElems m ∧ f ∣ m ∧ f < e ∧ f ∉ quadElems m

/-! ## Arithmetic of squares and extraction of a box -/

section

lemma sum_mod4 (x y : ℕ) : (x ^ 2 + y ^ 2) % 4 ≠ 3 := by
  have f : ∀ i j : Fin 4, (i.val ^ 2 + j.val ^ 2) % 4 ≠ 3 := by decide
  have h := f ⟨x % 4, by omega⟩ ⟨y % 4, by omega⟩
  simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using h

lemma sq3 (x : ℕ) : x ^ 2 % 3 = if 3 ∣ x then 0 else 1 := by
  have : ∀ i : Fin 3, i.val ^ 2 % 3 = if i.val = 0 then 0 else 1 := by decide
  have e := this ⟨x % 3, by omega⟩
  rw [Nat.pow_mod]
  simp only [Nat.dvd_iff_mod_eq_zero]
  exact e

lemma sq4 (x : ℕ) : x ^ 2 % 4 = if 2 ∣ x then 0 else 1 := by
  have : ∀ i : Fin 4, i.val ^ 2 % 4 = if 2 ∣ i.val then 0 else 1 := by decide
  rw [Nat.pow_mod]
  have e : (x % 4) ^ 2 % 4 = if 2 ∣ x % 4 then 0 else 1 := this ⟨x % 4, by omega⟩
  simpa only [show 2 ∣ x % 4 ↔ 2 ∣ x by omega] using e

lemma square_odd_eight {a : ℕ} (ha : a % 2 = 1) : (a % 8) * (a % 8) % 8 = 1 := by
  have H : ∀ x : Fin 8, x.val % 2 = 1 → x.val * x.val % 8 = 1 := by decide
  exact H ⟨a % 8, by omega⟩ (by change a % 8 % 2 = 1; omega)

lemma odd_sq8 {z : ℕ} (hz : z % 2 = 1) : z ^ 2 % 8 = 1 := by
  rw [pow_two, Nat.mul_mod]
  exact square_odd_eight hz

lemma power_eight {p : ℕ} (hp : p % 2 = 1) (n : ℕ) :
    p ^ n % 8 = if 2 ∣ n then 1 else p % 8 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases he : 2 ∣ k
    · rw [if_pos he, if_neg (show ¬ 2 ∣ k + 1 by omega), one_mul, Nat.mod_mod]
    · rw [if_neg he, if_pos (show 2 ∣ k + 1 by omega)]
      exact square_odd_eight hp

lemma odd_entry {r x y w : ℕ} (hr : r % 2 = 1)
    (e : w ^ 2 = r ^ 2 + x ^ 2 + y ^ 2) : w % 2 = 1 ∧ 2 ∣ x ∧ 2 ∣ y := by
  have h := congrArg (fun t : ℕ => t % 4) e
  rw [Nat.add_mod, Nat.add_mod (r ^ 2), sq4, sq4, sq4, sq4] at h
  split_ifs at h <;> omega

/-- A prime three modulo four dividing the first factor has even
valuation there if it is absent from the second factor. -/
lemma norm_part {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (H : ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ a → ¬ q ∣ b)
    (h : (∃ X Y : ℕ, (a * b) = X ^ 2 + Y ^ 2)) : (∃ X Y : ℕ, a = X ^ 2 + Y ^ 2) := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq h3
  have hpr := Nat.prime_of_mem_primeFactors hq
  have hdiv := Nat.dvd_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hpr⟩
  have hh : q ∈ (a * b).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hpr, dvd_mul_of_dvd_left hdiv _, by positivity⟩
  have ht := Nat.eq_sq_add_sq_iff.mp h q hh h3
  rwa [padicValNat.mul (by omega) (by omega), padicValNat.eq_zero_of_not_dvd
    (H q hpr h3 hdiv), add_zero] at ht

lemma inert_avoid {p r x y w : ℕ} (hp : p.Prime) (hi : p % 4 = 3) (hr : ¬ p ∣ r)
    (hw : p ∣ w) (e : w ^ 2 = r ^ 2 + x ^ 2 + y ^ 2) : ¬ p ∣ x := by
  intro hx
  have : Fact p.Prime := ⟨hp⟩
  have hw0 := (ZMod.natCast_eq_zero_iff w p).mpr hw
  have hx0 := (ZMod.natCast_eq_zero_iff x p).mpr hx
  have hr0 : (r : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff r p).mp hr
  have he := congrArg (Nat.cast : ℕ → ZMod p) e
  have h0 : (r : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 0 := by simpa [hw0, hx0] using he.symm
  have ht : ((y : ZMod p)/(r : ZMod p)) ^ 2 = -1 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hr0), neg_one_mul]
    exact eq_neg_of_add_eq_zero_right h0
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one ht hi

lemma entry_details {m e : ℕ} (he : e ∈ quadElems m) :
    ∃ x y z w : ℕ, x ∣ m ∧ y ∣ m ∧ z ∣ m ∧ w ∣ m ∧ 0 < x ∧ x < y ∧ y < z ∧ z < w ∧
      w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧ (e = x ∨ e = y ∨ e = z ∨ e = w) ∧ w ∈ quadElems m := by
  obtain ⟨_, x, hx, y, hy, z, hz, w, hw, hxy, hyz, H, which⟩ := Finset.mem_filter.mp he
  have xp := Nat.pos_of_mem_divisors hx
  have hl : z < w := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    nlinarith only [H, this, xp, show 0 < y by omega]
  exact ⟨x, y, z, w, (Nat.mem_divisors.mp hx).1, (Nat.mem_divisors.mp hy).1,
    (Nat.mem_divisors.mp hz).1, (Nat.mem_divisors.mp hw).1, xp, hxy, hyz, hl, H.symm, which,
    Finset.mem_filter.mpr ⟨hw, x, hx, y, hy, z, hz, w, hw, hxy, hyz, H, Or.inr (Or.inr (Or.inr rfl))⟩⟩

lemma diagonal_even {x y z w h : ℕ}
    (hw : 0 < w) (hx : x ∣ w * h) (hy : y ∣ w * h) (hz : z ∣ w * h)
    (e : w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) : 2 ∣ h := by
  induction w using Nat.strong_induction_on generalizing x y z with
  | h w ih =>
    have mod4 := congrArg (fun n : ℕ => n % 4) e
    rw [Nat.add_mod, Nat.add_mod (x ^ 2), sq4, sq4, sq4, sq4] at mod4
    by_cases he : 2 ∣ w
    · obtain ⟨u, rfl⟩ := he
      obtain ⟨r, rfl⟩ : 2 ∣ x := by split_ifs at mod4 <;> omega
      obtain ⟨s, rfl⟩ : 2 ∣ y := by split_ifs at mod4 <;> omega
      obtain ⟨t, rfl⟩ : 2 ∣ z := by split_ifs at mod4 <;> omega
      rw [mul_assoc] at hx hy hz
      exact ih u (by omega) (by omega) (x := r) (y := s) (z := t)
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hx)
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hy)
        (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hz) (by linarith only [e])
    have wh : 2 ∣ w * h := by
      have alt : 2 ∣ x ∨ 2 ∣ y ∨ 2 ∣ z := by split_ifs at mod4 <;> omega
      exact alt.elim (fun h => h.trans hx)
        (fun h => h.elim (fun a => a.trans hy) (fun b => b.trans hz))
    exact (Nat.prime_two.dvd_mul.mp wh).resolve_left he

variable {x y z w m p q E a b : ℕ}

lemma no_same_three (n9 : ¬ 9 ∣ m) (dx : x ∣ m) (dy : y ∣ m)
    (dz : z ∣ m) (dw : w ∣ m) (e : w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) (hw : 3 ∣ w) :
    ¬ 3 ∣ x := by
  intro hx
  have H := congrArg (fun a : ℕ => a % 3) e
  rw [Nat.add_mod, Nat.add_mod (x ^ 2), sq3, sq3, sq3, sq3, if_pos hw, if_pos hx] at H
  obtain ⟨u, rfl⟩ : 3 ∣ y := by split_ifs at H; omega
  obtain ⟨v, rfl⟩ : 3 ∣ z := by split_ifs at H; omega
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨a, rfl⟩ := hw
  have n (q : ℕ) (dq : 3 * q ∣ m) : ¬ 3 ∣ q := fun h =>
    n9 ((Nat.mul_dvd_mul_left 3 h).trans dq)
  have h : a ^ 2 = s ^ 2 + u ^ 2 + v ^ 2 := by linarith only [e]
  have f := congrArg (fun b : ℕ => b % 3) h
  rw [Nat.add_mod, Nat.add_mod (s ^ 2), sq3, sq3, sq3, sq3, if_neg (n a dw),
    if_neg (n s dx), if_neg (n u dy), if_neg (n v dz)] at f
  omega

lemma drop_two {w x y z : ℕ} (e : w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) (hw : 2 ∣ w) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  have H := congrArg (fun a : ℕ => a % 4) e
  rw [Nat.add_mod, Nat.add_mod (x ^ 2), sq4, sq4, sq4, sq4, if_pos hw] at H
  split_ifs at H; omega

lemma no_inert_sum (hq : q.Prime) (mod4 : q % 4 = 3) (div : q ∣ x ^ 2 + y ^ 2) : q ∣ x := by
  by_contra no
  have : Fact q.Prime := ⟨hq⟩
  have hx : (x : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff x q).mp no
  have he := (ZMod.natCast_eq_zero_iff (x ^ 2 + y ^ 2) q).mpr div
  have hf : (y : ZMod q) ^ 2 + (x : ZMod q) ^ 2 = 0 := by simpa [add_comm] using he
  have eq : ((y : ZMod q)/x) ^ 2 = -1 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hx), neg_one_mul]
    exact eq_neg_of_add_eq_zero_left hf
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one eq mod4

lemma only_split (ep : 0 < E) (odd : E % 2 = 1)
    (hi : ∀ q : ℕ, q.Prime → q ∣ E → q % 4 ≠ 3) : E % 4 = 1 := by
  induction E using Nat.strong_induction_on with
  | h E ih =>
    by_cases one : E = 1
    · omega
    obtain ⟨q, hq, dq⟩ := Nat.exists_prime_and_dvd one
    have hq4 : q % 4 = 1 := by
      have := hi q hq dq
      have := hq.eq_two_or_odd
      have ne : q ≠ 2 := by rintro rfl; omega
      omega
    obtain ⟨u, rfl⟩ := dq
    have up := Nat.pos_of_mul_pos_left ep
    have ou : u % 2 = 1 := by
      have : ¬ 2 ∣ u := fun h => absurd (dvd_mul_of_dvd_right h q) (by omega)
      omega
    have lt : u < q * u := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt up
    have h := ih u lt up ou (fun k hk kd => hi k hk (dvd_mul_of_dvd_right kd _))
    rw [Nat.mul_mod, h, hq4]

lemma cop_no (hx : x.Coprime E) (hq : q.Prime) (d : q ∣ E) : ¬ q ∣ x := by
  intro qx
  exact hq.not_dvd_one (hx.gcd_eq_one ▸ Nat.dvd_gcd qx d)

lemma product_odd (h : x * y % 2 = 1) : x % 2 = 1 ∧ y % 2 = 1 := by
  have hx : ¬ 2 ∣ x := fun f => absurd (dvd_mul_of_dvd_left f y) (by omega)
  have hy : ¬ 2 ∣ y := fun f => absurd (dvd_mul_of_dvd_right f x) (by omega)
  omega

lemma six_lower (hx : 0 < x) (xy : x < y) (yz : y < z) (zw : z < w)
    (e : w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) : 6 < w := by
  by_contra! le
  have W : w ^ 2 ≤ 36 := Nat.pow_le_pow_left le 2
  have z4 : z ≤ 5 := by omega
  interval_cases w <;> interval_cases z <;> interval_cases y <;> interval_cases x <;> norm_num at e

lemma rational_norm (hn : 0 < a) (hb : 0 < b)
    (h : (∃ X Y : ℕ, (a * b ^ 2) = X ^ 2 + Y ^ 2)) : (∃ X Y : ℕ, a = X ^ 2 + Y ^ 2) := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq hi
  have pr := Nat.prime_of_mem_primeFactors hq
  have div := Nat.dvd_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨pr⟩
  have hv : q ∈ (a * b ^ 2).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr, dvd_mul_of_dvd_left div _, by positivity⟩
  have ev := Nat.eq_sq_add_sq_iff.mp h q hv hi
  rw [padicValNat.mul hn.ne' (pow_pos hb 2).ne', padicValNat.pow] at ev
  rw [Nat.even_iff] at ev ⊢
  omega

lemma norm_ok (ha : (∃ X Y : ℕ, a = X ^ 2 + Y ^ 2)) : (a % 4 ≠ 3 ∧ a % 8 ≠ 6 ∧ a % 16 ≠ 12) := by
  obtain ⟨x, y, h⟩ := ha
  have u : ∀ i j : Fin 16, (i.val ^ 2 + j.val ^ 2) % 16 ≠ 12 ∧
      (i.val ^ 2 + j.val ^ 2) % 16 ≠ 6 ∧ (i.val ^ 2 + j.val ^ 2) % 16 ≠ 14 := by decide +kernel
  have v : (x ^ 2 + y ^ 2) % 16 ≠ 12 ∧ (x ^ 2 + y ^ 2) % 16 ≠ 6 ∧ (x ^ 2 + y ^ 2) % 16 ≠ 14 := by
    simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using
      u ⟨x % 16, by omega⟩ ⟨y % 16, by omega⟩
  have x4 := sum_mod4 x y
  omega

end

/-! ## Permuting and scaling the three legs -/

section

variable {m w e x y z k T d : ℕ}

lemma swap_first (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) : (x ∣ m ∧ e ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < x ∧ 0 < e ∧ 0 < y ∧ x ≠ e ∧ x ≠ y ∧ e ≠ y ∧
      w ^ 2 = x ^ 2 + e ^ 2 + y ^ 2) := by
  obtain ⟨hed, hxd, hyd, hwd, hep, hxp, hyp, hex, hey, hxy, heq⟩ := id h
  exact ⟨hxd, hed, hyd, hwd, hxp, hep, hyp, hex.symm, hxy, hey, by linarith only [heq]⟩

lemma swap_last (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) : (e ∣ m ∧ y ∣ m ∧ x ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < y ∧ 0 < x ∧ e ≠ y ∧ e ≠ x ∧ y ≠ x ∧
      w ^ 2 = e ^ 2 + y ^ 2 + x ^ 2) := by
  obtain ⟨hed, hxd, hyd, hwd, hep, hxp, hyp, hex, hey, hxy, heq⟩ := id h
  exact ⟨hed, hyd, hxd, hwd, hep, hyp, hxp, hey, hex, hxy.symm, by linarith only [heq]⟩

lemma leg_lt (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) : e < w := by
  obtain ⟨_, _, _, _, _, hxp, _, _, _, _, heq⟩ := id h
  by_contra! l
  nlinarith only [Nat.pow_le_pow_left l 2, heq, Nat.pow_le_pow_left (show 1 ≤ x from hxp) 2, sq_nonneg y]

lemma diag_pos (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) : 0 < w := by
  obtain ⟨_, _, _, _, hep, _, _, _, _, _, _⟩ := id h
  exact hep.trans (leg_lt h)

lemma sort_legs (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) : ∃ a b c, (a ∣ m ∧ b ∣ m ∧ c ∣ m ∧ w ∣ m ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      w ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) ∧ a < b ∧ b < c := by
  obtain ⟨_, _, _, _, _, _, _, hex, hey, hxy, _⟩ := id h
  by_cases a : e < x
  · by_cases b : x < y
    · exact ⟨_, _, _, h, a, b⟩
    by_cases c : e < y
    · exact ⟨_, _, _, (swap_last h), c, by omega⟩
    exact ⟨_, _, _, (swap_first (swap_last h)), by omega, a⟩
  by_cases b : e < y
  · exact ⟨_, _, _, (swap_first h), by omega, b⟩
  by_cases c : x < y
  · exact ⟨_, _, _, (swap_last (swap_first h)), c, by omega⟩
  exact ⟨_, _, _, (swap_last (swap_first (swap_last h))), by omega, by omega⟩

lemma mark_diag (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) (hm : 0 < m) : w ∈ quadElems m := by
  obtain ⟨a, b, c, u, ab, bc⟩ := (sort_legs h)
  obtain ⟨u_ed, u_xd, u_yd, u_wd, _, _, _, _, _, _, u_eq⟩ := id u
  have mem (d : ℕ) (sd : d ∣ m) : d ∈ m.divisors := Nat.mem_divisors.mpr ⟨sd, hm.ne'⟩
  exact Finset.mem_filter.mpr ⟨mem _ u_wd, a, mem _ u_ed, b, mem _ u_xd, c, mem _ u_yd, w,
    mem _ u_wd, ab, bc, u_eq.symm, by simp⟩

lemma diag_gt_six (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) : 6 < w := by
  obtain ⟨a, b, c, u, ab, bc⟩ := (sort_legs h)
  obtain ⟨_, _, _, _, u_ep, _, _, _, _, _, u_eq⟩ := id u
  exact six_lower u_ep ab bc (leg_lt (swap_first (swap_last u))) u_eq

lemma scale_box (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) (hm : 0 < m) (kp : 0 < k)
    (de : k * e ∣ m) (dx : k * x ∣ m) (dy : k * y ∣ m) (dw : k * w ∣ m) : k * w ∈ quadElems m := by
  obtain ⟨_, _, _, _, hep, hxp, hyp, hex, hey, hxy, heq⟩ := id h
  have u : ((k * e) ∣ m ∧ (k * x) ∣ m ∧ (k * y) ∣ m ∧ (k * w) ∣ m ∧
      0 < (k * e) ∧ 0 < (k * x) ∧ 0 < (k * y)
          ∧ (k * e) ≠ (k * x) ∧ (k * e) ≠ (k * y) ∧ (k * x) ≠ (k * y) ∧
      (k * w) ^ 2 = (k * e) ^ 2 + (k * x) ^ 2 + (k * y) ^ 2) := by
    refine ⟨de, dx, dy, dw, Nat.mul_pos kp hep, Nat.mul_pos kp hxp, Nat.mul_pos kp hyp,
      fun f => hex (Nat.eq_of_mul_eq_mul_left kp f), fun f => hey (Nat.eq_of_mul_eq_mul_left kp f),
      fun f => hxy (Nat.eq_of_mul_eq_mul_left kp f), ?_⟩
    rw [mul_pow, mul_pow, mul_pow, mul_pow, heq]
    ring
  exact (mark_diag u) hm

lemma alternatives (he : e ∈ quadElems m) :
    (∃ x y w, (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) ∨ (∃ a b c, (a ∣ m ∧ b ∣ m ∧ c ∣ m ∧ e ∣ m ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      e ^ 2 = a ^ 2 + b ^ 2 + c ^ 2)) := by
  obtain ⟨a, b, c, w, da, db, dc, dw, ap, ab, bc, _, eq, which, _⟩ := entry_details he
  have f : (a ∣ m ∧ b ∣ m ∧ c ∣ m ∧ w ∣ m ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      w ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) :=
        ⟨da, db, dc, dw, ap, by omega, by omega, by omega, by omega, by omega, eq⟩
  rcases which with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨_, _, _, f⟩
  · exact Or.inl ⟨_, _, _, (swap_first f)⟩
  · exact Or.inl ⟨_, _, _, (swap_first (swap_last f))⟩
  exact Or.inr ⟨_, _, _, f⟩

lemma initial_leg
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (d : e ∣ m) (l : e ≤ 6) :
    ∃ x y w, (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2) := by
  obtain ⟨x, y, z, w, _, _, _, _, xp, xy, yz, zw, f, _, mw⟩ := entry_details hone
  have mark := hdown mw d (l.trans (six_lower xp xy yz zw f).le)
  refine (alternatives mark).resolve_right ?_
  rintro ⟨a, b, c, v⟩
  exact (diag_gt_six v).not_ge l

lemma odd_diag
    (hn4 : ¬ 4 ∣ m)
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) : w % 2 = 1 := by
  obtain ⟨hed, hxd, hyd, hwd, _, _, _, _, _, _, heq⟩ := id h
  obtain ⟨a, r⟩ := hwd
  have l (t : ℕ) (d : t ∣ m) : t ∣ w * a := by rwa [← r]
  have b := diagonal_even (diag_pos h) (l _ hed) (l _ hxd) (l _ hyd) heq
  by_contra! o
  exact hn4 (r.symm ▸ (Nat.mul_dvd_mul (show 2 ∣ w by omega) b))

lemma even_leg
    (hn4 : ¬ 4 ∣ m)
    (he : e ∈ quadElems m) (t : 2 ∣ e) :
    ∃ x y w, (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2) := by
  refine (alternatives he).resolve_right ?_
  rintro ⟨a, b, c, v⟩
  have := (odd_diag hn4 v)
  omega

lemma box_eq (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) : w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, heq⟩ := h
  exact heq

end

/-! ## The numerator of the reduced ratio of diagonal to leg -/

section

variable {m w e x y A B G p : ℕ}

lemma even_sq (h : x % 4 = 2) : x ^ 2 % 16 = 4 := by
  rw [Nat.pow_mod]
  have : x % 16 = 2 ∨ x % 16 = 6 ∨ x % 16 = 10 ∨ x % 16 = 14 := by omega
  rcases this with t | t | t | t <;> rw [t]

lemma even_class
    (hn4 : ¬ 4 ∣ m)
    (d : x ∣ m) (h : 2 ∣ x) : x % 4 = 2 := by
  have : ¬ 4 ∣ x := fun u => hn4 (u.trans d)
  omega

lemma plus_eight
    (hn4 : ¬ 4 ∣ m)
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) (ee : e % 2 = 1) :
    w ^ 2 % 16 = (e ^ 2 + 8) % 16 := by
  obtain ⟨_, hxd, hyd, _, _, _, _, _, _, _, heq⟩ := id h
  obtain ⟨_, u, v⟩ := odd_entry ee heq
  rw [heq, Nat.add_mod, Nat.add_mod (e ^ 2), even_sq ((even_class hn4) hxd u),
    even_sq ((even_class hn4) hyd v)]
  omega

/-- The reduced difference and sum have no common inert prime.
Their product is a sum of two squares after cancellation of a square. -/
lemma residue_num (hg : 0 < G) (co : B.Coprime A) (lt : B < A)
    (eq : (A * G) ^ 2 = (B * G) ^ 2 + x ^ 2 + y ^ 2) :
    ((A - B) % 4 ≠ 3 ∧ (A - B) % 8 ≠ 6 ∧ (A - B) % 16 ≠ 12) ∧
        ((A + B) % 4 ≠ 3 ∧ (A + B) % 8 ≠ 6 ∧ (A + B) % 16 ≠ 12) := by
  have d1 : 0 < A - B := by omega
  have d2 : 0 < A + B := by omega
  have H : (∃ X Y : ℕ, ((A - B) * (A + B)) = X ^ 2 + Y ^ 2) := by
    apply rational_norm (b := G) (by positivity) hg
    refine ⟨x, y, ?_⟩
    have f : (A - B) * (A + B) + B ^ 2 = A ^ 2 := by
      obtain ⟨k, ek⟩ := Nat.exists_eq_add_of_le lt.le
      rw [ek, Nat.add_sub_cancel_left]
      ring
    linarith only [eq, congrArg (fun i : ℕ => i * G ^ 2) f]
  have bad (q : ℕ) (hp : q.Prime) (hr : q % 4 = 3) (dk : q ∣ A - B) (dp : q ∣ A + B) :
      False := by
    have dqa : q ∣ 2 * B := by
      rw [show 2 * B = (A + B) - (A - B) by omega]
      exact Nat.dvd_sub dp dk
    have dqb : q ∣ 2 * A := by rw [show 2 * A = (A - B) + (A + B) by omega]; exact dvd_add dk dp
    have n2 : ¬ q ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
    exact cop_no co hp ((hp.dvd_mul.mp dqb).resolve_left n2) ((hp.dvd_mul.mp dqa).resolve_left n2)
  refine ⟨norm_ok (norm_part d1 d2 bad H), ?_⟩
  rw [mul_comm] at H
  exact norm_ok (norm_part d2 d1 (fun q hq hr u v => bad q hq hr v u) H)

/-- The two factors A - B and A + B pass the residue tests for sums
of two squares. When B is odd, their product is eight modulo sixteen. -/
lemma numerator_class
    (hn4 : ¬ 4 ∣ m)
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2))
    (co : A.Coprime B) (ew : w = A * G) (ee : e = B * G) : A % 4 = 3 := by
  obtain ⟨hed, _, _, _, _, _, _, _, _, _, heq⟩ := id h
  have wp := (diag_pos h)
  have odd := (odd_diag hn4 h)
  have ne := (leg_lt h)
  have gp : 0 < G := by rw [ew] at wp; exact Nat.pos_of_mul_pos_left wp
  have lt : B < A := Nat.lt_of_mul_lt_mul_right (ew ▸ ee ▸ ne : B * G < A * G)
  obtain ⟨oa, og⟩ := product_odd (by rwa [← ew] : A * G % 2 = 1)
  have eq := heq
  rw [ew, ee] at eq
  have r := residue_num gp co.symm lt eq
  by_cases b : B % 2 = 0
  · have t : B % 4 = 2 := by
      have : ¬ 4 ∣ B :=
        fun d => hn4 ((show 4 ∣ e by rw [ee]; exact dvd_mul_of_dvd_left d _).trans hed)
      omega
    omega
  have oe : e % 2 = 1 := by rw [ee, Nat.mul_mod, og, show B % 2 = 1 by omega]
  have mod16 := (plus_eight hn4 h) oe
  have diff : (A - B) * (A + B) % 16 = 8 := by
    have q : (A - B) * (A + B) * G ^ 2 + e ^ 2 = w ^ 2 := by
      have f : (A - B) * (A + B) + B ^ 2 = A ^ 2 := by
        obtain ⟨k, ek⟩ := Nat.exists_eq_add_of_le lt.le
        rw [ek, Nat.add_sub_cancel_left]
        ring
      rw [ew, ee]
      linarith only [congrArg (fun i : ℕ => i * G ^ 2) f]
    have u : (A - B) * (A + B) * G ^ 2 % 16 = 8 := by omega
    have v := odd_sq8 og
    rw [Nat.mul_mod] at u
    have : G ^ 2 % 16 = 1 ∨ G ^ 2 % 16 = 9 := by omega
    rcases this with t | t <;> rw [t] at u <;> omega
  have tab : ∀ i j : Fin 16, i.val * j.val % 16 = 8 → i.val % 2 = 0 → j.val % 2 = 0 →
      i.val % 8 ≠ 6 → i.val ≠ 12 → j.val % 8 ≠ 6 → j.val ≠ 12 → (i.val + j.val) % 8 = 6 := by decide
  rw [Nat.mul_mod] at diff
  have v := tab ⟨(A - B) % 16, by omega⟩ ⟨(A + B) % 16, by omega⟩ diff
  simp only at v
  omega

end

/-! ## A leg twice an odd number when eight does not divide m -/

section

variable {m M e x y w A B G r p q : ℕ}

/-- A box with even diagonal halves to one at the half-modulus. -/
lemma halve_box (h : (e ∣ 2 * M ∧ x ∣ 2 * M ∧ y ∣ 2 * M ∧ w ∣ 2 * M ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧ w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) (ew : 2 ∣ w) :
    ∃ a b c d : ℕ, e = 2 * a ∧ x = 2 * b ∧ y = 2 * c ∧ w = 2 * d ∧ (a ∣ M ∧ b ∣ M ∧ c ∣ M ∧ d ∣ M ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) := by
  obtain ⟨ed, xd, yd, wd, ep, xp, yp, nx, ny, xy, eq⟩ := h
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩ := drop_two eq ew
  obtain ⟨d, rfl⟩ := ew
  have half {t : ℕ} (d : 2 * t ∣ 2 * M) : t ∣ M :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) d
  exact ⟨a, b, c, d, rfl, rfl, rfl, rfl, half ed, half xd, half yd, half wd, by omega, by omega,
    by omega, by omega, by omega, by omega, by linarith only [eq]⟩

/-- For any leg twice an odd integer the reduced numerator rule extends
to moduli divisible by four, provided eight still does not divide m. -/
lemma even_numerator (hn8 : ¬ 8 ∣ m) (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) (he : e % 4 = 2 ∨ 2 ∣ w)
    (co : A.Coprime B) (fw : w = A * G) (fe : e = B * G) : A % 4 = 3 := by
  by_cases ew : 2 ∣ w
  · obtain ⟨M, rfl⟩ := ew.trans (show w ∣ m from h.2.2.2.1)
    obtain ⟨a, b, c, d, ra, _, _, rd, H⟩ := halve_box h ew
    have eg : 2 ∣ G := by
      by_contra no
      have de : 2 ∣ e := by omega
      rw [fw] at ew
      rw [fe] at de
      exact cop_no co Nat.prime_two ((Nat.prime_two.dvd_mul.mp de).resolve_right no)
        ((Nat.prime_two.dvd_mul.mp ew).resolve_right no)
    obtain ⟨g, rfl⟩ := eg
    have n4 : ¬ 4 ∣ M := fun t => hn8 (Nat.mul_dvd_mul_left 2 t)
    exact numerator_class n4 H co (G := g) (by linarith only [rd, fw]) (by linarith only [ra, fe])
  have ee := he.resolve_right ew
  have gp : 0 < G := by
    have wp := diag_pos h
    rw [fw] at wp
    exact Nat.pos_of_mul_pos_left wp
  have lt : B < A := Nat.lt_of_mul_lt_mul_right (fw ▸ fe ▸ leg_lt h : B * G < A * G)
  have t := box_eq h
  rw [fw, fe] at t
  have u := residue_num gp co.symm lt t
  have ow : A * G % 2 = 1 := by rw [← fw]; omega
  obtain ⟨oa, og⟩ := product_odd ow
  have db : 2 ∣ B := (Nat.prime_two.dvd_mul.mp (show 2 ∣ B * G by rw [← fe]; omega)).resolve_right
    (by omega)
  have nb : ¬ 4 ∣ B := fun k => absurd (dvd_mul_of_dvd_left k G) (by rw [← fe]; omega)
  omega

/-- If nine is absent, the diagonal in every box through six has an
inert prime divisor above three. -/
lemma six_prime (hn8 : ¬ 8 ∣ m) (hn9 : ¬ 9 ∣ m) (h : (6 ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < 6 ∧ 0 < x ∧ 0 < y ∧ 6 ≠ x ∧ 6 ≠ y ∧ x ≠ y ∧
      w ^ 2 = 6 ^ 2 + x ^ 2 + y ^ 2)) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ w ∧ p % 4 = 3 := by
  obtain ⟨ed, dx, dy, dw, _, _, _, _, _, _, eq⟩ := id h
  have nw : ¬ 3 ∣ w := fun d => no_same_three hn9 ed dx dy dw eq d (by decide)
  obtain ⟨a, b, co, f, g⟩ := Nat.exists_coprime w 6
  have u := even_numerator hn8 h (Or.inl (by decide)) co f g
  have hit : ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p % 4 = 3 := by
    by_contra! no
    have := only_split (by omega : 0 < a) (by omega) no
    omega
  obtain ⟨p, hp, dp, rp⟩ := hit
  have pd : p ∣ w := dp.trans ⟨_, f⟩
  have np : p ≠ 3 := by rintro rfl; contradiction
  exact ⟨p, hp, by omega, pd, rp⟩

end

/-! ## A single inert prime p above three when four and nine are absent -/

section

variable {m p q a t n i j k x y z w r u b : ℕ}

lemma rest_pos
    (hm0 : 0 < m) (hmul : m = p ^ a * (6 * n)) : 0 < n := by
  have h := hm0
  by_contra! no
  rw [hmul, show n = 0 by omega] at h
  omega

lemma prime_six
    (hpr : p.Prime) (hp6 : 6 < p) : p.Coprime 6 :=
  hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp6)

lemma prime_rest
    (hpr : p.Prime) (hp4 : p % 4 = 3) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1) : p.Coprime n := by
  apply hpr.coprime_iff_not_dvd.mpr
  intro h
  have := hdiv p h
  omega

lemma prime_cofactor
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3)
    (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1) : p.Coprime (6 * n) :=
      (prime_six hpr hp6).mul_right (prime_rest hpr hp4 hdiv)

lemma prime_free
    (hpr : p.Prime) (hp4 : p % 4 = 3) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (t : ℕ) (dt : t ∣ n) : ¬ p ∣ t :=
  fun d => (hpr.coprime_iff_not_dvd.mp (prime_rest hpr hp4 hdiv)) (d.trans dt)

lemma six_dvd
    (hmul : m = p ^ a * (6 * n))
    (di : i ≤ a) (dt : t ∣ n) :
    6 * t * p ^ i ∣ m := by
  rw [hmul, mul_comm _ (p ^ i)]
  exact Nat.mul_dvd_mul (pow_dvd_pow p di) (Nat.mul_dvd_mul_left _ dt)

/-- Write m = p^a * (6 * n), with every divisor of n one modulo four.
For a leg divisible by three the diagonal is coprime to six. Its
full power of p cannot divide the leg, by the numerator rule. -/
lemma higher_power
    (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m) (hpr : p.Prime)
    (hmul : m = p ^ a * (6 * n)) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (h : (r ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < r ∧ 0 < x ∧ 0 < y ∧ r ≠ x ∧ r ≠ y ∧ x ≠ y ∧
      w ^ 2 = r ^ 2 + x ^ 2 + y ^ 2))
    (d : 3 ∣ r) : ∃ j v, j ≤ a ∧ v ∣ n ∧ w = p ^ j * v ∧ ¬ p ^ j ∣ r := by
  obtain ⟨hed, hxd, hyd, hwd, _, _, _, _, _, _, heq⟩ := id h
  have o := (odd_diag hn4 h)
  have d3 : ¬ 3 ∣ w := fun u => no_same_three hn9 hed hxd hyd hwd heq u d
  have c : w.Coprime 6 := by
    have c2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ w by omega)).symm
    exact c2.mul_right (Nat.prime_three.coprime_iff_not_dvd.mpr d3).symm
  have dw : w ∣ p ^ a * n := c.dvd_of_dvd_mul_left (by rw [← mul_left_comm, ← hmul]; exact hwd)
  obtain ⟨u, v, du, dv, hv⟩ := Nat.dvd_mul.mp dw
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hpr).mp du
  refine ⟨j, v, hj, dv, hv.symm, ?_⟩
  intro dp
  obtain ⟨A, B, co, eq, er⟩ := Nat.exists_coprime w r
  have odd := (numerator_class hn4 h) co eq er
  have d' : w ∣ r * v := hv ▸ Nat.mul_dvd_mul_right dp v
  set g := w.gcd r
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (diag_pos h)
  rw [eq, er, mul_right_comm B _ v] at d'
  have av := co.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right
    gp d')
  have := hdiv A (av.trans dv)
  omega

end

/-! ## Scaling to the full power of p -/

section

variable {m p a n i j k x y z w e t v : ℕ}

/-- An inert prime power dividing the diagonal and one leg divides
both remaining legs. Iterate the prime case after scaling down. -/
lemma shared (hp : p.Prime) (inert : p % 4 = 3) (eq : w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)
    (d : p ^ j ∣ w) (f : p ^ j ∣ x) : p ^ j ∣ e := by
  induction j generalizing w e x y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ'] at d f
    have dw := (dvd_mul_right p _).trans d
    have dx := (dvd_mul_right p _).trans f
    have de : p ∣ e := by by_contra ne; exact inert_avoid hp inert ne dw eq dx
    have dy : p ∣ y := by
      by_contra ne
      exact inert_avoid hp inert ne dw (x := x) (y := e) (by linarith only [eq]) dx
    obtain ⟨u, rfl⟩ := dw
    obtain ⟨r, rfl⟩ := de
    obtain ⟨b, rfl⟩ := dx
    obtain ⟨c, rfl⟩ := dy
    rw [pow_succ']
    apply Nat.mul_dvd_mul_left
    apply ih (w := u) (x := b) (y := c) _
      (Nat.dvd_of_mul_dvd_mul_left hp.pos d) (Nat.dvd_of_mul_dvd_mul_left hp.pos f)
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    simp only [mul_pow, ← mul_add] at eq
    simpa only [mul_pow] using eq

lemma lower_divisor
    (hpr : p.Prime) (hmul : m = p ^ a * (6 * n))
    (d : x ∣ m) (f : ¬ p ^ j ∣ x) :
    x ∣ p ^ (j - 1) * (6 * n) := by
  rw [hmul] at d
  obtain ⟨q, u, hq, hu, rfl⟩ := Nat.dvd_mul.mp d
  obtain ⟨r, _, rfl⟩ := (Nat.dvd_prime_pow hpr).mp hq
  have lo : r < j := by
    by_contra! l
    exact f ((pow_dvd_pow p l).trans (dvd_mul_right _ _))
  exact Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) hu

/-- The other two legs also miss the power p^j. Multiplication by
p^(a-j) preserves all four divisibilities. -/
lemma scale_to_top
    (hm0 : 0 < m) (hpr : p.Prime) (hp4 : p % 4 = 3) (hmul : m = p ^ a * (6 * n))
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) (b : j ≤ a) (dv : v ∣ 6 * n)
    (form : w = p ^ j * v) (f : ¬ p ^ j ∣ e) : p ^ a * v ∈ quadElems m := by
  obtain ⟨hed, hxd, hyd, _, _, _, _, _, _, _, heq⟩ := id h
  have dw : p ^ j ∣ w := ⟨v, form⟩
  have fx : ¬ p ^ j ∣ x := fun t => f (shared hpr hp4 heq dw t)
  have fy : ¬ p ^ j ∣ y := fun t => f (shared hpr hp4 (box_eq (swap_last h)) dw t)
  have d (t : ℕ) (dt : t ∣ m) (ft : ¬ p ^ j ∣ t) : p ^ (a - j) * t ∣ m := by
    have r := (lower_divisor hpr hmul) dt ft
    rw [hmul]
    apply (Nat.mul_dvd_mul_left (p ^ (a - j)) r).trans
    rw [← mul_assoc, ← pow_add]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow p (by omega)) _
  have r : p ^ (a - j) * w = p ^ a * v := by rw [form, ← mul_assoc, ← pow_add, Nat.sub_add_cancel b]
  rw [← r]
  exact (scale_box h) hm0 (pow_pos hpr.pos _) (d _ hed f) (d _ hxd fx) (d _ hyd fy)
    (by rw [r, hmul]; exact Nat.mul_dvd_mul_left _ dv)

lemma top_power_marked
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp4 : p % 4 = 3) (hmul : m = p ^ a * (6 * n))
    (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1) : p ^ a ∈ quadElems m := by
  obtain ⟨x, y, w, h⟩ := (initial_leg hone hdown) hd6 le_rfl
  obtain ⟨j, v, b, dv, eq, f⟩ := (higher_power hn4 hn9 hpr hmul hdiv) h (by decide)
  have u := (scale_to_top hm0 hpr hp4 hmul) h b (dv.trans (dvd_mul_left n 6)) eq f
  apply hdown u
  · rw [hmul]; exact dvd_mul_right _ _
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_dvd_of_pos dv (rest_pos hm0 hmul))

lemma top_six_missing
    (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m) (hpr : p.Prime)
    (hmul : m = p ^ a * (6 * n)) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1) : 6 * p ^ a ∉ quadElems m := by
  intro h
  obtain ⟨x, y, w, b⟩ := (even_leg hn4) h (dvd_mul_of_dvd_left (by decide) _)
  obtain ⟨j, v, l, _, _, f⟩ := (higher_power hn4 hn9 hpr hmul hdiv) b
      (dvd_mul_of_dvd_left (by decide) _)
  exact f ((pow_dvd_pow p l).trans (dvd_mul_left _ _))

lemma first_bound
    (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hmul : m = p ^ a * (6 * n))
    (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (mark : e ∈ quadElems m) : e < 6 * p ^ a := by
  by_contra! high
  exact (top_six_missing hn4 hn9 hpr hmul hdiv)
      (hdown mark (by simpa using (six_dvd hmul) (le_refl a) (one_dvd _)) high)

end

/-! ## The last marked multiple of p^a with multiplier dividing n -/

section

variable {m p a n i j c x y z w t v : ℕ}

/-- The maximal multiplier c exists and is either one or five,
since the marked multiples of p^a are below six times p^a. -/
lemma choose_peak
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp4 : p % 4 = 3) (hmul : m = p ^ a * (6 * n))
    (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1) : ∃ c, (0 < c ∧ c ≤ 5 ∧ p ^ a * c ∈ quadElems m ∧
      ∀ v : ℕ, v ∣ n → p ^ a * v ∈ quadElems m → v ≤ c) := by
  have base : p ^ a * 1 ∈ quadElems m :=
    by simpa using (top_power_marked hm0 hd6 hn4 hn9 hone hdown hpr hp4 hmul hdiv)
  have cap (v : ℕ) (dv : v ∣ n) (u : p ^ a * v ∈ quadElems m) : v = 1 ∨ v = 5 := by
    have r := (first_bound hn4 hn9 hdown hpr hmul hdiv) u
    have h : v < 6 := Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm 6] at r)
    have := hdiv v dv
    omega
  by_cases h : p ^ a * 5 ∈ quadElems m
  · refine ⟨5, by decide, le_rfl, h, ?_⟩
    intro v dv m'
    have := cap v dv m'
    omega
  refine ⟨1, by decide, by decide, base, ?_⟩
  intro v dv m'
  rcases cap v dv m' with rfl | rfl
  · exact le_rfl
  contradiction

/-- A jump of two powers would leave only p squared times a divisor
of n in the reduced numerator. That is one modulo four. -/
lemma no_jump
    (hn4 : ¬ 4 ∣ m) (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3)
    (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (h : ((6 * t * p ^ i) ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < (6 * t * p ^ i) ∧ 0 < x ∧ 0 < y ∧ (6 * t * p ^ i) ≠ x ∧ (6 * t * p ^ i) ≠ y ∧ x ≠ y ∧
      w ^ 2 = (6 * t * p ^ i) ^ 2 + x ^ 2 + y ^ 2))
    (dt : t ∣ n) (dv : v ∣ n) (f : w = p ^ (i + 2) * v) : False := by
  obtain ⟨A, B, co, eq, er⟩ := Nat.exists_coprime w (6 * t * p ^ i)
  set G := w.gcd (6 * t * p ^ i)
  have gp : 0 < G := Nat.gcd_pos_of_pos_left _ (diag_pos h)
  have sign := (numerator_class hn4 h) co eq er
  have av : A ∣ p ^ 2 * v := by
    have d : w ∣ 6 * t * p ^ i * (p ^ 2 * v) := ⟨6 * t, by rw [f, pow_add]; ring⟩
    rw [eq, er, mul_right_comm B] at d
    exact co.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right gp d)
  have pa : p ^ 2 ∣ A := by
    have u : w ∣ A * (6 * t * p ^ i) := ⟨B, by rw [eq, er]; ring⟩
    have d : p ^ i * p ^ 2 ∣ p ^ i * (A * (6 * t)) := by
      rw [← pow_add, show p ^ i * (A * (6 * t)) = A * (6 * t * p ^ i) by ring]
      exact (show p ^ (i + 2) ∣ w from ⟨v, f⟩).trans u
    have qt := hpr.coprime_iff_not_dvd.mpr ((prime_free hpr hp4 hdiv) _ dt)
    exact (((prime_six hpr hp6).mul_right qt).pow_left 2).dvd_of_dvd_mul_right
      (Nat.dvd_of_mul_dvd_mul_left (pow_pos hpr.pos i) d)
  obtain ⟨u, rfl⟩ := pa
  have dn := (Nat.dvd_of_mul_dvd_mul_left (pow_pos hpr.pos 2) av).trans dv
  rw [Nat.mul_mod, Nat.pow_mod, hp4, hdiv u dn] at sign
  contradiction

lemma next_power
    (hm0 : 0 < m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m) (hpr : p.Prime)
    (hp6 : 6 < p) (hp4 : p % 4 = 3) (hmul : m = p ^ a * (6 * n))
    (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (hpeak : 0 < c ∧ c ≤ 5 ∧ p ^ a * c ∈ quadElems m ∧
      ∀ v : ℕ, v ∣ n → p ^ a * v ∈ quadElems m → v ≤ c)
    (h : ((6 * t * p ^ i) ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < (6 * t * p ^ i) ∧ 0 < x ∧ 0 < y ∧ (6 * t * p ^ i) ≠ x ∧ (6 * t * p ^ i) ≠ y ∧ x ≠ y ∧
      w ^ 2 = (6 * t * p ^ i) ^ 2 + x ^ 2 + y ^ 2))
    (dt : t ∣ n) (l : a ≤ i + 2) :
    ∃ v, v ∣ n ∧ w = p ^ (i + 1) * v ∧ 1 ≤ v ∧ v ≤ c := by
  obtain ⟨j, v, b, dv, f, nj⟩ := (higher_power hn4 hn9 hpr hmul hdiv) h (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (by decide) _) _)
  have f' := (scale_to_top hm0 hpr hp4 hmul) h b (dv.trans (dvd_mul_left n 6)) f nj
  have ll : i < j := by
    by_contra! ge
    exact nj ((pow_dvd_pow p ge).trans (dvd_mul_left _ _))
  have ne : j ≠ i + 2 := by
    intro e
    rw [e] at f
    exact (no_jump hn4 hpr hp6 hp4 hdiv) h dt dv f
  rw [show j = i + 1 by omega] at f
  exact ⟨v, dv, f, Nat.pos_of_dvd_of_pos dv (rest_pos hm0 hmul), hpeak.2.2.2 _ dv f'⟩

/-- At exponent a - 2 the possible diagonal has just one more
power of p. Consequently 6t cannot lie in the interval from cp to cp². -/
lemma forbidden_interval
    (hm0 : 0 < m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (hmul : m = p ^ a * (6 * n))
    (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (hpeak : 0 < c ∧ c ≤ 5 ∧ p ^ a * c ∈ quadElems m ∧
      ∀ v : ℕ, v ∣ n → p ^ a * v ∈ quadElems m → v ≤ c)
    (dt : t ∣ n) (i2 : i + 2 = a) (upper : 6 * t ≤ c * p ^ 2) :
    6 * t < c * p := by
  have mark : 6 * t * p ^ i ∈ quadElems m := by
    apply hdown hpeak.2.2.1 ((six_dvd hmul) (by omega) dt)
    rw [← i2, pow_add, show p ^ i * p ^ 2 * c = c * p ^ 2 * p ^ i by ring]
    exact Nat.mul_le_mul_right _ upper
  obtain ⟨x, y, w, h⟩ := (even_leg hn4) mark (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (by decide) _) _)
  obtain ⟨v, _, f, _, hi⟩ := (next_power hm0 hn4 hn9 hpr hp6 hp4 hmul hdiv hpeak) h dt (by omega)
  have ew := (leg_lt h)
  rw [f, pow_succ, show p ^ i * p * v = v * p * p ^ i by ring] at ew
  exact (Nat.lt_of_mul_lt_mul_right ew).trans_le (Nat.mul_le_mul_right _ hi)

end

/-! ## Controlling the remaining factor n through the forbidden interval -/

section

variable {m p q n a i c x y w e t : ℕ}

lemma scale_by_prime (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) (hm : 0 < m) (hq : q.Prime) (dm : q ∣ m)
    (ne : ¬ q ∣ e) (nx : ¬ q ∣ x) (ny : ¬ q ∣ y) (nw : ¬ q ∣ w) : q * w ∈ quadElems m := by
  obtain ⟨hed, hxd, hyd, hwd, _, _, _, _, _, _, _⟩ := id h
  have d (t : ℕ) (nd : ¬ q ∣ t) (dt : t ∣ m) : q * t ∣ m :=
    (hq.coprime_iff_not_dvd.mpr nd).mul_dvd_of_dvd_of_dvd dm dt
  exact (scale_box h) hm hq.pos (d _ ne hed) (d _ nx hxd) (d _ ny hyd) (d _ nw hwd)

/-- Any larger prime q would be absent from the entire box through
6 times p^(a-1). Scaling that box by q contradicts maximality of c. -/
lemma prime_bound
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (ha0 : 0 < a)
    (hmul : m = p ^ a * (6 * n)) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (hpeak : 0 < c ∧ c ≤ 5 ∧ p ^ a * c ∈ quadElems m ∧
      ∀ v : ℕ, v ∣ n → p ^ a * v ∈ quadElems m → v ≤ c)
    (hq : q.Prime) (dq : q ∣ n) : q ≤ c * p := by
  obtain ⟨i, hi⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  have d : 6 * 1 * p ^ i ∣ m := (six_dvd hmul) (by omega) (one_dvd _)
  have lt : 6 * 1 * p ^ i ≤ p ^ a := by
    rw [hi, pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have me := hdown (top_power_marked hm0 hd6 hn4 hn9 hone hdown hpr hp4 hmul hdiv) d lt
  obtain ⟨x, y, w, h⟩ := (even_leg hn4) me
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)
  obtain ⟨_, _, _, _, hep, hxp, hyp, _, _, _, _⟩ := id h
  obtain ⟨v, _, f, l, u⟩ :=
    (next_power hm0 hn4 hn9 hpr hp6 hp4 hmul hdiv hpeak) h (one_dvd _) (by omega)
  have pp := hpr.pos
  have di : p ^ i ∣ w := (pow_dvd_pow p (show i ≤ i + 1 by omega)).trans (dvd_trans
    (dvd_mul_right _ _) (dvd_of_eq f.symm))
  have de : p ^ i ∣ 6 * 1 * p ^ i := dvd_mul_left _ _
  have dx : p ^ i ∣ x := shared hpr hp4 (box_eq (swap_first h)) di de
  have dy : p ^ i ∣ y := shared hpr hp4 (box_eq (swap_first (swap_last h))) di de
  by_contra! ge
  have q0 := (prime_free hpr hp4 hdiv) _ dq
  have co := (hpr.coprime_iff_not_dvd.mpr q0).pow_left i
  have nw (v' : ℕ) (pv : 0 < v') (dv : p ^ i ∣ v') (le : v' ≤ w) : ¬ q ∣ v' := by
    intro dv'
    have l1 := (Nat.le_of_dvd pv (co.mul_dvd_of_dvd_of_dvd dv dv')).trans le
    have l2 : p ^ i * q ≤ p ^ i * (c * p) := by
      apply l1.trans
      rw [f, pow_succ, mul_assoc, mul_comm c]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u)
    exact ge.not_ge (Nat.le_of_mul_le_mul_left l2 (pow_pos pp _))
  have qm : q ∣ m := dq.trans ((dvd_mul_left _ 6).trans (hmul.symm ▸ dvd_mul_left (6 * n) (p ^ a)))
  have mark := (scale_by_prime h) hm0 hq qm (nw _ hep de (leg_lt h).le)
    (nw _ hxp dx (leg_lt (swap_first h)).le)
        (nw _ hyp dy (leg_lt (swap_first (swap_last h))).le) (nw _ (diag_pos h) di le_rfl)
  have base : p ^ a ≤ w := by rw [f, hi]; exact Nat.le_mul_of_pos_right _ l
  have lower : p ^ a * q ≤ q * w := by rw [mul_comm]; exact Nat.mul_le_mul_left _ base
  have bound := hpeak.2.2.2 q dq (hdown mark
    (by rw [hmul]; exact Nat.mul_dvd_mul_left _ (dq.trans (dvd_mul_left _ _))) lower)
  exact ge.not_ge (bound.trans (Nat.le_mul_of_pos_right _ pp))

lemma small_primes
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (ha0 : 0 < a)
    (hmul : m = p ^ a * (6 * n)) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (hpeak : 0 < c ∧ c ≤ 5 ∧ p ^ a * c ∈ quadElems m ∧
      ∀ v : ℕ, v ∣ n → p ^ a * v ∈ quadElems m → v ≤ c)
    (aa : 2 ≤ a) (hq : q.Prime) (dq : q ∣ n) : q < p := by
  have le := (prime_bound hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 ha0 hmul hdiv hpeak) hq dq
  have up : 6 * q ≤ c * p ^ 2 := by
    calc
      6 * q ≤ p * (c * p) := Nat.mul_le_mul hp6.le le
      _ = _ := by ring
  have h := (forbidden_interval hm0 hn4 hn9 hdown hpr hp6 hp4 hmul hdiv hpeak) dq
      (show a - 2 + 2 = a by omega) up
  have := Nat.mul_le_mul_right p hpeak.2.1
  omega

/-- Starting at one, multiply in one prime at a time. Each is
smaller than p, so the forbidden interval cannot be crossed. -/
lemma bound_divisors
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (ha0 : 0 < a)
    (hmul : m = p ^ a * (6 * n)) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (hpeak : 0 < c ∧ c ≤ 5 ∧ p ^ a * c ∈ quadElems m ∧
      ∀ v : ℕ, v ∣ n → p ^ a * v ∈ quadElems m → v ≤ c)
    (aa : 2 ≤ a) (dt : t ∣ n) : 6 * t < c * p := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases one : t = 1
    · have l := Nat.le_mul_of_pos_left p hpeak.1
      have := hp6
      omega
    obtain ⟨q, hq, f⟩ := Nat.exists_prime_and_dvd one
    have cp := (small_primes hm0 hd6 hn4 hn9 hone hdown
        hpr hp6 hp4 ha0 hmul hdiv hpeak) aa hq (f.trans dt)
    obtain ⟨b, rfl⟩ := f
    have po := Nat.pos_of_dvd_of_pos dt (rest_pos hm0 hmul)
    have bp := Nat.pos_of_mul_pos_left po
    have lt : b < q * b := by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt bp
    have l := ih b lt ((dvd_mul_left _ _).trans dt)
    apply (forbidden_interval hm0 hn4 hn9 hdown hpr hp6 hp4 hmul hdiv hpeak) dt
        (show a - 2 + 2 = a by omega)
    have u := Nat.mul_le_mul l.le cp.le
    linarith only [u]

end

/-! ## Exclusion of the marked divisor 3 times p^a -/

section

variable {m p a n e x y z w i c : ℕ}

lemma three_small
    (hpr : p.Prime) (hp4 : p % 4 = 3)
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ (3 * p ^ a) ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      (3 * p ^ a) ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) :
    ¬ p ^ a ∣ e := by
  obtain ⟨_, _, _, _, hep, hxp, hyp, hex, hey, hxy, _⟩ := id h
  intro f
  have d := dvd_mul_left (p ^ a) 3
  have dx := shared hpr hp4 (box_eq (swap_first h)) d f
  have dy := shared hpr hp4 (box_eq (swap_first (swap_last h))) d f
  have poss (r : ℕ) (u : p ^ a ∣ r) (rp : 0 < r) (lt : r < 3 * p ^ a) : r = p ^ a ∨ r = 2 * p ^ a :=
    by
    obtain ⟨k, rfl⟩ := u
    rw [mul_comm 3] at lt
    have lk := Nat.lt_of_mul_lt_mul_left lt
    have kp := Nat.pos_of_mul_pos_left rp
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl <;> omega
  have := poss _ f hep (leg_lt h)
  have := poss _ dx hxp (leg_lt (swap_first h))
  have := poss _ dy hyp (leg_lt (swap_first (swap_last h)))
  omega

lemma three_bound
    (hm0 : 0 < m) (hn9 : ¬ 9 ∣ m) (hpr : p.Prime) (hp4 : p % 4 = 3)
    (hmul : m = p ^ a * (6 * n))
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ (3 * p ^ a) ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      (3 * p ^ a) ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) :
    e ≤ p ^ (a - 1) * (2 * n) := by
  obtain ⟨hed, hxd, hyd, hwd, _, _, _, _, _, _, heq⟩ := id h
  have r : ¬ 3 ∣ e := no_same_three hn9 hed hxd hyd hwd heq (dvd_mul_right _ _)
  have u := (lower_divisor hpr hmul) hed ((three_small hpr hp4 h))
  have d : e ∣ p ^ (a - 1) * (2 * n) := by
    apply (Nat.prime_three.coprime_iff_not_dvd.mpr r).symm.dvd_of_dvd_mul_left
    rw [show 3 * (p ^ (a - 1) * (2 * n)) = p ^ (a - 1) * (6 * n) by ring]
    exact u
  have := (rest_pos hm0 hmul)
  have := hpr.pos
  exact Nat.le_of_dvd (by positivity) d

lemma three_high
    (hm0 : 0 < m) (hn9 : ¬ 9 ∣ m) (hpr : p.Prime) (hp4 : p % 4 = 3)
    (ha0 : 0 < a) (hmul : m = p ^ a * (6 * n))
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ (3 * p ^ a) ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      (3 * p ^ a) ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) : 5 * p < 6 * n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, heq⟩ := id h
  have v := (three_bound hm0 hn9 hpr hp4 hmul h)
  have u := (three_bound hm0 hn9 hpr hp4 hmul (swap_first h))
  have t := (three_bound hm0 hn9 hpr hp4 hmul (swap_first (swap_last h)))
  have b := heq
  have f : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel ha0]
  rw [f] at b
  have lim : (p ^ (a - 1)) ^ 2 * (9 * p ^ 2) ≤ (p ^ (a - 1)) ^ 2 * (12 * n ^ 2) := by
    linarith only [b, Nat.pow_le_pow_left v 2, Nat.pow_le_pow_left u 2, Nat.pow_le_pow_left t 2]
  have l := Nat.le_of_mul_le_mul_left lim (pow_pos (pow_pos hpr.pos _) _)
  by_contra! no
  nlinarith only [l, Nat.pow_le_pow_left no 2, Nat.pow_le_pow_left hpr.pos 2]

lemma three_exp
    (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m) (hpr : p.Prime) (hp4 : p % 4 = 3)
    (ha0 : 0 < a)
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ (3 * p ^ a) ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      (3 * p ^ a) ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) : 2 ≤ a := by
  obtain ⟨hed, hxd, hyd, hwd, _, _, _, _, _, _, heq⟩ := id h
  by_contra! low
  have aa : a = 1 := by omega
  have d : ¬ 3 ∣ e := no_same_three hn9 hed hxd hyd hwd heq (dvd_mul_right _ _)
  have t := (three_small hpr hp4 h)
  rw [aa, pow_one] at t
  have co : (3 * p ^ a).Coprime e := by
    rw [aa, pow_one]
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr d).mul_left
      (hpr.coprime_iff_not_dvd.mpr t)
  have u := (numerator_class hn4 h) co (mul_one _).symm (mul_one _).symm
  rw [aa, pow_one, Nat.mul_mod, hp4] at u
  contradiction

/-- If this were a leg it would require a higher power of p. As a
diagonal all its legs would be small, forcing 5p < 6n ≤ cp ≤ 5p. -/
lemma top_three_missing
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (ha0 : 0 < a)
    (hmul : m = p ^ a * (6 * n)) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1) : 3 * p ^ a ∉ quadElems m := by
  intro mark
  rcases alternatives mark with ⟨x, y, w, h⟩ | ⟨e, x, y, h⟩
  · obtain ⟨j, v, l, _, _, f⟩ := (higher_power hn4 hn9 hpr hmul hdiv) h (dvd_mul_right _ _)
    exact f ((pow_dvd_pow p l).trans (dvd_mul_left _ _))
  have exp := (three_exp hn4 hn9 hpr hp4 ha0 h)
  have lo := (three_high hm0 hn9 hpr hp4 ha0 hmul h)
  obtain ⟨c, u⟩ := (choose_peak hm0 hd6 hn4 hn9 hone hdown hpr hp4 hmul hdiv)
  have lt := (bound_divisors hm0 hd6 hn4 hn9 hone hdown
      hpr hp6 hp4 ha0 hmul hdiv u) exp (dvd_refl n)
  have := Nat.mul_le_mul_right p u.2.1
  omega

lemma strict_bound
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (ha0 : 0 < a)
    (hmul : m = p ^ a * (6 * n)) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (mark : e ∈ quadElems m) : e < 3 * p ^ a := by
  by_contra! high
  apply (top_three_missing hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 ha0 hmul hdiv)
  apply hdown mark _ high
  rw [hmul, mul_comm 3]
  exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_left (by decide) _)

lemma unique_top
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (ha0 : 0 < a)
    (hmul : m = p ^ a * (6 * n)) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (m' : p ^ a * c ∈ quadElems m) (dv : c ∣ n) : c = 1 := by
  have less := (strict_bound hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 ha0 hmul hdiv) m'
  rw [mul_comm 3] at less
  have h := Nat.lt_of_mul_lt_mul_left less
  have := hdiv _ dv
  omega

lemma peak_one
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (ha0 : 0 < a)
    (hmul : m = p ^ a * (6 * n)) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1) :
        (0 < 1 ∧ 1 ≤ 5 ∧ p ^ a * 1 ∈ quadElems m ∧
      ∀ v : ℕ, v ∣ n → p ^ a * v ∈ quadElems m → v ≤ 1) :=
  ⟨by decide, by decide,
    by simpa using (top_power_marked hm0 hd6 hn4 hn9 hone hdown hpr hp4 hmul hdiv),
    fun _ dv f => ((unique_top hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 ha0 hmul hdiv) f dv).le⟩

lemma bound_rest
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (ha0 : 0 < a)
    (hmul : m = p ^ a * (6 * n)) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (aa : 2 ≤ a) : 6 * n < p := by
  simpa using (bound_divisors hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 ha0 hmul hdiv
      (peak_one hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 ha0 hmul hdiv)) aa (dvd_refl n)

end

/-! ## The box through one forces the exponent down to one -/

section

variable {m p a n e x y w t v i j : ℕ}

lemma pure_diagonal
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (ha0 : 0 < a)
    (hmul : m = p ^ a * (6 * n)) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) (d : 3 ∣ e) :
    ∃ j : ℕ, j ≤ a ∧ w = p ^ j ∧ ¬ p ^ j ∣ e := by
  obtain ⟨j, v, b, dv, f, fr⟩ := (higher_power hn4 hn9 hpr hmul hdiv) h d
  have c := (unique_top hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 ha0 hmul hdiv)
      ((scale_to_top hm0 hpr hp4 hmul) h b (dv.trans (dvd_mul_left n 6)) f fr) dv
  rw [c, mul_one] at f
  exact ⟨j, b, f, fr⟩

lemma prime_class
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (ha0 : 0 < a)
    (hmul : m = p ^ a * (6 * n)) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1) : p % 8 = 7 := by
  obtain ⟨x, y, w, h⟩ := (initial_leg hone hdown) ((by decide : 3 ∣ 6).trans hd6) (by decide)
  obtain ⟨hed, hxd, hyd, hwd, _, _, _, _, _, _, heq⟩ := id h
  obtain ⟨j, _, f, _⟩ :=
    (pure_diagonal hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 ha0 hmul hdiv) h (dvd_refl _)
  have d : ¬ 3 ∣ w := fun u => no_same_three hn9 hed hxd hyd hwd heq u (dvd_refl _)
  have co := (Nat.prime_three.coprime_iff_not_dvd.mpr d).symm
  have sign := (numerator_class hn4 h) co (mul_one _).symm (mul_one _).symm
  have b : w ^ 2 % 16 = 1 := (plus_eight hn4 h) (by decide)
  have rem : w % 8 = 7 := by
    by_contra ne
    rw [Nat.pow_mod] at b
    rcases (show w % 16 = 3 ∨ w % 16 = 11 by omega) with l | l <;> rw [l] at b <;> contradiction
  rw [f, power_eight (by omega)] at rem
  split_ifs at rem <;> omega

lemma divide_rest
    (hpr : p.Prime) (hmul : m = p ^ a * (6 * n))
    (dt : t ∣ m) (nt : ¬ p ∣ t) : t ∣ 6 * n := by
  rw [hmul] at dt
  exact ((hpr.coprime_iff_not_dvd.mpr nt).symm.pow_right a).dvd_of_dvd_mul_left dt

lemma must_touch
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (ha0 : 0 < a)
    (hmul : m = p ^ a * (6 * n)) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2))
    (ne : ¬ p ∣ e) (nw : ¬ p ∣ w) : p ∣ x ∨ p ∣ y := by
  obtain ⟨hed, hxd, hyd, hwd, _, _, _, _, _, _, _⟩ := id h
  by_contra! bad
  have f (r : ℕ) (d : r ∣ m) (nr : ¬ p ∣ r) : p ^ a * r ∣ m := by
    rw [hmul]
    exact Nat.mul_dvd_mul_left _ ((divide_rest hpr hmul) d nr)
  have u := (scale_box h) hm0 (pow_pos hpr.pos a) (f _ hed ne)
    (f _ hxd bad.1) (f _ hyd bad.2) (f _ hwd nw)
  have lim := (strict_bound hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 ha0 hmul hdiv) u
  rw [mul_comm 3] at lim
  have := Nat.lt_of_mul_lt_mul_left lim
  have := (diag_gt_six h)
  omega

/-- A diagonal divisible by p here would have to be a power of p.
The square classes modulo sixteen for the boxes at one and three disagree. -/
lemma unit_diag_free
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (ha0 : 0 < a)
    (hmul : m = p ^ a * (6 * n)) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (h : (1 ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < 1 ∧ 0 < x ∧ 0 < y ∧ 1 ≠ x ∧ 1 ≠ y ∧ x ≠ y ∧
      w ^ 2 = 1 ^ 2 + x ^ 2 + y ^ 2)) : ¬ p ∣ w := by
  obtain ⟨_, _, _, hwd, _, _, _, _, _, _, _⟩ := id h
  intro d
  have dw := hwd
  rw [hmul] at dw
  obtain ⟨r, v, dr, dv, form⟩ := Nat.dvd_mul.mp dw
  obtain ⟨j, l, rfl⟩ := (Nat.dvd_prime_pow hpr).mp dr
  have f : ¬ p ^ j ∣ 1 := by
    have pd := (hpr.dvd_mul.mp (form.symm ▸ d : p ∣ p ^ j * v)).resolve_right
      (fun k => (hpr.coprime_iff_not_dvd.mp (prime_cofactor hpr hp6 hp4 hdiv)) (k.trans dv))
    exact fun k => hpr.not_dvd_one (pd.trans k)
  have lim := (strict_bound hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 ha0 hmul hdiv)
      ((scale_to_top hm0 hpr hp4 hmul) h l dv form.symm f)
  rw [mul_comm 3] at lim
  have v3 := Nat.lt_of_mul_lt_mul_left lim
  have o := (odd_diag hn4 h)
  rw [← form] at o
  have := (product_odd o).2
  have ha : w = p ^ j := by rw [← form, show v = 1 by omega, mul_one]
  have odd : p % 2 = 1 := by omega
  have h8 : w % 8 = 1 ∨ w % 8 = 7 := by
    rw [ha, power_eight odd, (prime_class hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 ha0 hmul hdiv)]
    split_ifs <;> omega
  have b : w ^ 2 % 16 = 9 := (plus_eight hn4 h) (by decide)
  rw [Nat.pow_mod] at b
  rcases (show w % 16 = 1 ∨ w % 16 = 7 ∨ w % 16 = 9 ∨ w % 16 = 15 by omega) with t | t | t | t <;>
    rw [t] at b <;> contradiction

lemma exponent_one
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (ha0 : 0 < a)
    (hmul : m = p ^ a * (6 * n)) (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1) : a = 1 := by
  obtain ⟨x, y, w, h⟩ := (initial_leg hone hdown) (one_dvd _) (by decide)
  obtain ⟨_, _, _, hwd, _, hxp, hyp, _, _, _, _⟩ := id h
  have nw := (unit_diag_free hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 ha0 hmul hdiv) h
  have ow := Nat.le_of_dvd (Nat.mul_pos (by decide) (rest_pos hm0 hmul))
      ((divide_rest hpr hmul) hwd nw)
  by_contra ne
  have low := (bound_rest hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 ha0 hmul hdiv) (by omega)
  rcases (must_touch hm0 hd6 hn4 hn9 hone hdown
      hpr hp6 hp4 ha0 hmul hdiv) h hpr.not_dvd_one nw with d | d
  · exact (Nat.le_of_dvd hxp d).not_gt ((leg_lt (swap_first h)).trans_le ow |>.trans low)
  exact (Nat.le_of_dvd hyp d).not_gt ((leg_lt (swap_first (swap_last h))).trans_le ow |>.trans low)

end

/-! ## The diagonal is now fixed for every leg divisible by three -/

section

variable {m p n e x y w t v : ℕ}

lemma fixed_diag
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (hmul : m = p ^ 1 * (6 * n))
    (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) (d : 3 ∣ e) : w = p := by
  obtain ⟨j, b, form, nj⟩ :=
    (pure_diagonal hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 Nat.zero_lt_one hmul hdiv) h d
  have ne : j ≠ 0 := by rintro rfl; simp at nj
  rwa [show j = 1 by omega, pow_one] at form

lemma diag_min
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (hmul : m = p ^ 1 * (6 * n))
    (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) : p ≤ w := by
  obtain ⟨_, _, _, _, hep, hxp, hyp, _, _, _, _⟩ := id h
  by_contra! lt
  have n (r : ℕ) (rp : 0 < r) (rw : r ≤ w) : ¬ p ∣ r := Nat.not_dvd_of_pos_of_lt rp (rw.trans_lt lt)
  exact ((must_touch hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 Nat.zero_lt_one hmul hdiv) h
      (n _ hep (leg_lt h).le) (n _ (diag_pos h) le_rfl)).elim
    (n _ hxp (leg_lt (swap_first h)).le) (n _ hyp (leg_lt (swap_first (swap_last h))).le)

lemma seven_sq
    (hn7 : ¬ 7 ∣ m)
    (dt : t ∣ m) :
    t ^ 2 % 7 = 1 ∨ t ^ 2 % 7 = 2 ∨ t ^ 2 % 7 = 4 := by
  have nz : ¬ 7 ∣ t := fun d => hn7 (d.trans dt)
  have ne : t % 7 ≠ 0 := mt Nat.dvd_of_mod_eq_zero nz
  have b := Nat.mod_lt t (by decide : 0 < 7)
  rw [Nat.pow_mod]
  interval_cases t % 7 <;> first | decide | omega

lemma not_square
    (hn7 : ¬ 7 ∣ m)
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) : w ^ 2 % 7 ≠ e ^ 2 % 7 := by
  obtain ⟨_, hxd, _, _, _, _, _, _, _, _, heq⟩ := id h
  intro u
  have d : 7 ∣ x ^ 2 + y ^ 2 := by
    rw [heq, add_assoc, Nat.add_mod] at u
    omega
  exact hn7 ((no_inert_sum (by decide : Nat.Prime 7) rfl d).trans hxd)

lemma prime_square
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn7 : ¬ 7 ∣ m)
    (hn9 : ¬ 9 ∣ m) (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (hmul : m = p ^ 1 * (6 * n))
    (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1) : p ^ 2 % 7 = 4 := by
  obtain ⟨x, y, w, h⟩ := (initial_leg hone hdown) hd6 le_rfl
  obtain ⟨_, _, _, hwd, _, _, _, _, _, _, _⟩ := id h
  obtain ⟨a, b, c, t⟩ := (initial_leg hone hdown) ((by decide : 3 ∣ 6).trans hd6) (by decide)
  obtain rfl := (fixed_diag hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 hmul hdiv) h (by decide)
  have sc := (fixed_diag hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 hmul hdiv) t (dvd_refl _)
  have u := (not_square hn7 h)
  have v := (not_square hn7 t)
  rw [sc] at v
  have := (seven_sq hn7) hwd
  norm_num at u v
  omega

/-- The leg carrying p must be 2p. The diagonal has the form 3v.
Its square and the other leg square determine the class of v² modulo seven. -/
lemma unit_shape
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn7 : ¬ 7 ∣ m)
    (hn9 : ¬ 9 ∣ m) (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (hmul : m = p ^ 1 * (6 * n))
    (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (h : (1 ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < 1 ∧ 0 < x ∧ 0 < y ∧ 1 ≠ x ∧ 1 ≠ y ∧ x ≠ y ∧
      w ^ 2 = 1 ^ 2 + x ^ 2 + y ^ 2)) (d : p ∣ x) :
    ∃ v, v ∣ n ∧ w = 3 * v ∧ 2 * p < 3 * v ∧ v ^ 2 % 7 = 2 := by
  obtain ⟨_, _, hyd, hwd, _, hxp, _, _, _, _, heq⟩ := id h
  have xx : x = 2 * p := by
    have h2 := (odd_entry (by decide) heq).2.1
    have co := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ p by omega)
    have dx := co.mul_dvd_of_dvd_of_dvd h2 d
    have bound := (strict_bound hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 Nat.zero_lt_one hmul hdiv)
        ((mark_diag h) hm0)
    rw [pow_one] at bound
    have le := (leg_lt (swap_first h)).trans bound
    by_contra ne
    obtain ⟨k, rfl⟩ := dx
    have : 2 ≤ k := by
      by_contra! lo
      interval_cases k
      · simp at hxp
      simp at ne
    have := Nat.mul_le_mul_left (2 * p) this
    omega
  have dw := (divide_rest hpr hmul) hwd
      ((unit_diag_free hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 Nat.zero_lt_one hmul hdiv) h)
  have ow := (odd_diag hn4 h)
  have tw : w ∣ 3 * n := by
    have co := (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ w by omega)).symm
    exact co.dvd_of_dvd_mul_left (by rwa [← mul_assoc])
  have tri : 3 ∣ w := by
    by_contra no
    have u := (Nat.prime_three.coprime_iff_not_dvd.mpr no).symm.dvd_of_dvd_mul_left tw
    have := hdiv _ u
    have := (numerator_class hn4 h) (Nat.coprime_one_right _) (mul_one _).symm (mul_one _).symm
    omega
  obtain ⟨v, rfl⟩ := tri
  have dv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) tw
  have vm := dv.trans ((dvd_mul_left n 6).trans
    (show 6 * n ∣ m by rw [hmul]; exact dvd_mul_left _ _))
  have sv := (seven_sq hn7) vm
  have t := (seven_sq hn7) hyd
  have z := (leg_lt (swap_first h))
  refine ⟨v, dv, rfl, by omega, ?_⟩
  have q := congrArg (fun a : ℕ => a % 7) heq
  rw [xx, mul_pow, mul_pow, Nat.add_mod, Nat.add_mod (1 ^ 2), Nat.mul_mod, Nat.mul_mod (2 ^ 2),
    (prime_square hm0 hd6 hn4 hn7 hn9 hone hdown hpr hp6 hp4 hmul hdiv)] at q
  rcases sv with f | f | f <;> rcases t with a | a | a <;> rw [f, a] at q
      <;> first | contradiction | assumption

end

/-! ## The two forced divisors 3t and 6t restrict the unit box -/

section

variable {m p n t v x y w : ℕ}

lemma m6
    (hmul : m = p ^ 1 * (6 * n))
    (dt : t ∣ n) : 6 * t ∣ m := by
  simpa only [pow_zero, mul_one] using (six_dvd hmul) (Nat.zero_le 1) dt

lemma square_class
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn7 : ¬ 7 ∣ m)
    (hn9 : ¬ 9 ∣ m) (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (hmul : m = p ^ 1 * (6 * n))
    (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (dt : t ∣ n) (mark : 6 * t ∈ quadElems m) : t ^ 2 % 7 = 1 := by
  have d : 3 * t ∣ m := (Nat.mul_dvd_mul_right (by decide : 3 ∣ 6) t).trans ((m6 hmul) dt)
  obtain ⟨x, y, w, h⟩ := (even_leg hn4) mark (dvd_mul_of_dvd_left (by decide) _)
  have f := (fixed_diag hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 hmul hdiv) h
      (dvd_mul_of_dvd_left (by decide) _)
  have lt : 6 * t < p := f ▸ (leg_lt h)
  have m3 := hdown mark d (by omega)
  have leg : ∃ a b c, ((3 * t) ∣ m ∧ a ∣ m ∧ b ∣ m ∧ c ∣ m ∧
      0 < (3 * t) ∧ 0 < a ∧ 0 < b ∧ (3 * t) ≠ a ∧ (3 * t) ≠ b ∧ a ≠ b ∧
      c ^ 2 = (3 * t) ^ 2 + a ^ 2 + b ^ 2) := by
    refine (alternatives m3).resolve_right ?_
    rintro ⟨a, b, c, t'⟩
    have := (diag_min hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 hmul hdiv) t'
    omega
  obtain ⟨a, b, c, g⟩ := leg
  have u := (not_square hn7 h)
  have v := (not_square hn7 g)
  rw [f, (prime_square hm0 hd6 hn4 hn7 hn9 hone hdown
      hpr hp6 hp4 hmul hdiv), mul_pow, Nat.mul_mod] at u
  rw [(fixed_diag hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 hmul hdiv) g (dvd_mul_right _ _),
      (prime_square hm0 hd6 hn4 hn7 hn9 hone hdown
          hpr hp6 hp4 hmul hdiv), mul_pow, Nat.mul_mod] at v
  have z := (seven_sq hn7) ((dvd_mul_left t _).trans d)
  rcases z with k | k | k
  · exact k
  · rw [k] at v; contradiction
  rw [k] at u
  contradiction

/-- If v were composite, both proper factors would have square
one modulo seven. Their product has square two. -/
lemma prime_unit
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn7 : ¬ 7 ∣ m)
    (hn9 : ¬ 9 ∣ m) (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (hmul : m = p ^ 1 * (6 * n))
    (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (dv : v ∣ n) (m3 : 3 * v ∈ quadElems m)
    (lo : 2 * p < 3 * v) (v2 : v ^ 2 % 7 = 2) : v.Prime := by
  have lp := hp6
  obtain ⟨q, hq, d⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
  have all (r : ℕ) (dr : r ∣ v) (l : 2 * r ≤ v) : r ^ 2 % 7 = 1 := by
    have dm := dr.trans dv
    exact (square_class hm0 hd6 hn4 hn7 hn9 hone hdown
        hpr hp6 hp4 hmul hdiv) dm (hdown m3 ((m6 hmul) dm) (by omega))
  obtain ⟨k, rfl⟩ := d
  have kp : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < q * k)
  by_cases one : k = 1
  · rwa [one, mul_one]
  have b := all k (dvd_mul_left k q) (Nat.mul_le_mul_right _ hq.two_le)
  have l : 2 * q ≤ q * k := by
    rw [mul_comm q]
    exact Nat.mul_le_mul_right _ (by omega)
  have a := all q (dvd_mul_right _ _) l
  rw [mul_pow, Nat.mul_mod, a, b] at v2
  contradiction

/-- A prime v above the bound could not occur in either even leg
of the box through three. Scaling by v would then exceed the strict bound. -/
lemma small_factor
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (hmul : m = p ^ 1 * (6 * n))
    (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1)
    (pv : v.Prime) (dv : v ∣ n) : 2 * v < p := by
  obtain ⟨x, y, w, h⟩ := (initial_leg hone hdown) ((by decide : 3 ∣ 6).trans hd6) (by decide)
  obtain ⟨_, _, _, _, _, hxp, hyp, _, _, _, heq⟩ := id h
  have f := (fixed_diag hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 hmul hdiv) h (dvd_refl _)
  have zm := hdiv v dv
  have c := pv.two_le
  have l : 3 < v := by omega
  have np : ¬ v ∣ p := by
    intro d
    have := (Nat.dvd_prime hpr).mp d
    have := hp4
    omega
  have vm := (dvd_mul_left v 6).trans ((m6 hmul) dv)
  by_contra! ge
  have low (u : ℕ) (du : 2 ∣ u) (up : 0 < u) (lim : u < w) : ¬ v ∣ u := by
    intro d
    have co := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ v by omega)
    have := Nat.le_of_dvd up (co.mul_dvd_of_dvd_of_dvd du d)
    omega
  obtain ⟨_, evx, evy⟩ := odd_entry (by decide) heq
  have big := (scale_by_prime h) hm0 pv vm (Nat.not_dvd_of_pos_of_lt (by decide) l)
    (low _ evx hxp (leg_lt (swap_first h)))
        (low _ evy hyp (leg_lt (swap_first (swap_last h)))) (by rwa [f])
  have u := (strict_bound hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 Nat.zero_lt_one hmul hdiv) big
  rw [f, pow_one] at u
  have := Nat.lt_of_mul_lt_mul_right u
  omega

theorem exponent_one_impossible
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn7 : ¬ 7 ∣ m)
    (hn9 : ¬ 9 ∣ m) (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hpr : p.Prime) (hp6 : 6 < p) (hp4 : p % 4 = 3) (hmul : m = p ^ 1 * (6 * n))
    (hdiv : ∀ t : ℕ, t ∣ n → t % 4 = 1) : False := by
  obtain ⟨x, y, w, h⟩ := (initial_leg hone hdown) (one_dvd _) (by decide)
  have u : ∃ v, v ∣ n ∧ w = 3 * v ∧ 2 * p < 3 * v ∧ v ^ 2 % 7 = 2 := by
    rcases (must_touch hm0 hd6 hn4 hn9 hone hdown
        hpr hp6 hp4 Nat.zero_lt_one hmul hdiv) h hpr.not_dvd_one
            ((unit_diag_free hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 Nat.zero_lt_one hmul hdiv) h) with d | d
    · exact (unit_shape hm0 hd6 hn4 hn7 hn9 hone hdown hpr hp6 hp4 hmul hdiv) h d
    exact (unit_shape hm0 hd6 hn4 hn7 hn9 hone hdown hpr hp6 hp4 hmul hdiv) (swap_last h) d
  obtain ⟨v, dv, f, l, v2⟩ := u
  have mark := (mark_diag h) hm0
  rw [f] at mark
  have := (small_factor hm0 hd6 hn4 hn9 hone hdown hpr hp6 hp4 hmul hdiv)
      ((prime_unit hm0 hd6 hn4 hn7 hn9 hone hdown hpr hp6 hp4 hmul hdiv) dv mark l v2) dv
  omega

end

/-! ## Removing the factorization hypothesis -/

section

variable {m p a n t : ℕ}

lemma extract_p (hp : p.Prime) (hm : 0 < m) :
    ∃ a n : ℕ, m = p ^ a * n ∧ ¬ p ∣ n := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases d : p ∣ m
    · obtain ⟨r, rfl⟩ := d
      have rp := Nat.pos_of_mul_pos_left hm
      have lt : r < p * r := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt rp
      obtain ⟨a, n, f, z⟩ := ih r lt rp
      exact ⟨a + 1, n, by rw [f, pow_succ', mul_assoc], z⟩
    exact ⟨0, m, by simp, d⟩

lemma sole_impossible
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn7 : ¬ 7 ∣ m)
    (hn9 : ¬ 9 ∣ m) (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
    (hp : (p.Prime ∧ 3 < p ∧ p ∣ m)) (r : p % 4 = 3)
    (only : ∀ q, (q.Prime ∧ 3 < q ∧ q ∣ m) → q % 4 = 3 → q = p) : False := by
  have l : 6 < p := by have := hp.2.1; omega
  have co := hp.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 6) l)
  obtain ⟨b, eq⟩ := id hd6
  have bp : 0 < b := Nat.pos_of_mul_pos_left (by rw [← eq]; exact hm0 : 0 < 6 * b)
  obtain ⟨a, n, u, free⟩ := extract_p hp.1 bp
  have f : m = p ^ a * (6 * n) := by rw [eq, u, mul_left_comm]
  have ap : 0 < a := by
    have d := hp.2.2
    by_contra! no
    rw [f, show a = 0 by omega, pow_zero, one_mul] at d
    exact free (co.dvd_of_dvd_mul_left d)
  have nm : 6 * n ∣ m := ⟨_, f.trans (mul_comm _ _)⟩
  have nn : n ∣ m := (dvd_mul_left _ 6).trans nm
  have n2 : ¬ 2 ∣ n := by
    intro d
    have := (Nat.mul_dvd_mul_left 6 d).trans nm
    have := hn4
    omega
  have n3 : ¬ 3 ∣ n := by
    intro d
    have := (Nat.mul_dvd_mul_left 6 d).trans nm
    have := hn9
    omega
  have split (t : ℕ) (dt : t ∣ n) : t % 4 = 1 := by
    have odd : t % 2 = 1 := by
      have : ¬ 2 ∣ t := fun h => n2 (h.trans dt)
      omega
    apply only_split (by omega) odd
    intro q hq dq rq
    have dn := dq.trans dt
    have q3 : q ≠ 3 := by rintro rfl; contradiction
    have hh := only q ⟨hq, by omega, dn.trans nn⟩ rq
    exact free (hh ▸ dn)
  have h1 := (exponent_one hm0 hd6 hn4 hn9 hone hdown hp.1 l r ap f split)
  subst a
  exact (exponent_one_impossible hm0 hd6 hn4 hn7 hn9 hone hdown hp.1 l r f split)

/-- In the case with exactly one factor of two, two distinct inert
primes above three are required. The exponents are unrestricted. -/
theorem two_inert
    (hm0 : 0 < m) (hd6 : 6 ∣ m) (hn4 : ¬ 4 ∣ m) (hn7 : ¬ 7 ∣ m)
    (hn9 : ¬ 9 ∣ m) (hone : 1 ∈ quadElems m)
    (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m) :
    ∃ p q : ℕ, (p.Prime ∧ 3 < p ∧ p ∣ m) ∧
        (q.Prime ∧ 3 < q ∧ q ∣ m) ∧ p ≠ q ∧ p % 4 = 3 ∧ q % 4 = 3 := by
  obtain ⟨x, y, w, h⟩ := (initial_leg hone hdown) hd6 le_rfl
  obtain ⟨p, pr, big, dp, r⟩ := six_prime (by omega) hn9 h
  have hp := And.intro pr (And.intro big (dp.trans h.2.2.2.1))
  by_contra no
  apply (sole_impossible hm0 hd6 hn4 hn7 hn9 hone hdown) hp r
  intro q hq v
  by_contra ne
  exact no ⟨p, q, hp, hq, Ne.symm ne, r, v⟩

end

/-! ## The second prime in the box through six -/

section

variable {m x y w t u : ℕ}

lemma square_one (ho : t % 2 = 1) (n3 : ¬ 3 ∣ t)
    (hf : ∀ q : ℕ, q.Prime → 3 < q → q ∣ t → q ^ 2 % 7 = 1) : t ^ 2 % 7 = 1 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases one : t = 1
    · rw [one]; decide
    obtain ⟨q, hq, dq⟩ := Nat.exists_prime_and_dvd one
    have q2 : q ≠ 2 := by rintro rfl; omega
    have q3 : q ≠ 3 := by rintro rfl; contradiction
    have s := hf q hq (by have := hq.two_le; omega) dq
    obtain ⟨r, rfl⟩ := dq
    have ro : r % 2 = 1 := (product_odd ho).2
    have rn : ¬ 3 ∣ r := fun d => n3 (dvd_mul_of_dvd_right d _)
    have lt : r < q * r := by
      simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt (show 0 < r by omega)
    have v := ih r lt ro rn (fun p hp l d => hf p hp l (dvd_mul_of_dvd_right d _))
    rw [mul_pow, Nat.mul_mod, s, v]

lemma scaled_square (hn9 : ¬ 9 ∣ m) (dt : t ∣ m) (ho : t % 2 = 1)
    (hf : ∀ q : ℕ, q.Prime → 3 < q → q ∣ t → q ^ 2 % 7 = 1) :
    t ^ 2 % 7 = if 3 ∣ t then 2 else 1 := by
  split_ifs with d
  · obtain ⟨r, rfl⟩ := d
    have rn : ¬ 3 ∣ r := fun c => hn9 ((Nat.mul_dvd_mul_left 3 c).trans dt)
    have v := square_one (product_odd ho).2 rn
      (fun p hp l f => hf p hp l (dvd_mul_of_dvd_right f _))
    rw [mul_pow, Nat.mul_mod, v]
    decide
  exact square_one ho d hf

lemma mod_seven_table (hn9 : ¬ 9 ∣ m) (dt : t ∣ m)
    (hf : ∀ q : ℕ, q.Prime → 3 < q → q ∣ t → q ^ 2 % 7 = 1) :
    (t % 2 = 1 → t ^ 2 % 7 = if 3 ∣ t then 2 else 1) ∧
    (t % 4 = 2 → t ^ 2 % 7 = if 3 ∣ t then 1 else 4) ∧
    (t % 8 = 4 → t ^ 2 % 7 = if 3 ∣ t then 4 else 2) := by
  have sc {k r : ℕ} (f : t = k * r) (ro : r % 2 = 1) :
      r ^ 2 % 7 = if 3 ∣ r then 2 else 1 := by
    subst t
    exact scaled_square hn9 ((dvd_mul_left _ _).trans dt) ro
      (fun p hp l d => hf p hp l (dvd_mul_of_dvd_right d _))
  refine ⟨fun o => scaled_square hn9 dt o hf, ?_, ?_⟩
  · intro o
    obtain ⟨r, f⟩ : 2 ∣ t := by omega
    have v := sc f (by omega)
    rw [f, mul_pow, Nat.mul_mod, v]
    split_ifs <;> first | decide | omega
  intro o
  obtain ⟨r, f⟩ : 4 ∣ t := by omega
  have v := sc f (by omega)
  rw [f, mul_pow, Nat.mul_mod, v]
  split_ifs <;> first | decide | omega

lemma parity_six (hn8 : ¬ 8 ∣ m) (h : (6 ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < 6 ∧ 0 < x ∧ 0 < y ∧ 6 ≠ x ∧ 6 ≠ y ∧ x ≠ y ∧
      w ^ 2 = 6 ^ 2 + x ^ 2 + y ^ 2)) :
    (x % 4 = 2 ∧ y % 2 = 1) ∨ (x % 2 = 1 ∧ y % 4 = 2) ∨ (x % 8 = 4 ∧ y % 8 = 4) := by
  obtain ⟨_, dx, dy, _, _, _, _, _, _, _, eq⟩ := h
  by_cases ew : 2 ∣ w
  · obtain ⟨_, ⟨a, rfl⟩, ⟨b, rfl⟩⟩ := drop_two eq ew
    obtain ⟨d, rfl⟩ := ew
    have v : d ^ 2 = 3 ^ 2 + a ^ 2 + b ^ 2 := by linarith only [eq]
    obtain ⟨_, ha, hb⟩ := odd_entry (by decide) v
    have nx : ¬ 8 ∣ 2 * a := fun u => hn8 (u.trans dx)
    have ny : ¬ 8 ∣ 2 * b := fun u => hn8 (u.trans dy)
    omega
  have tab : ∀ a b c : Fin 8, c.val % 2 = 1 →
      c.val ^ 2 % 8 = (6 ^ 2 + a.val ^ 2 + b.val ^ 2) % 8 →
      (a.val % 4 = 2 ∧ b.val % 2 = 1) ∨ (a.val % 2 = 1 ∧ b.val % 4 = 2) := by decide +kernel
  have r := tab ⟨x % 8, by omega⟩ ⟨y % 8, by omega⟩ ⟨w % 8, by omega⟩
  simp only at r
  have v : (w % 8) ^ 2 % 8 = (6 ^ 2 + (x % 8) ^ 2 + (y % 8) ^ 2) % 8 := by
    simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using congrArg (fun k : ℕ => k % 8) eq
  have := r (by omega) v
  omega

end

section

variable {m x y w : ℕ}

/-- A second prime can be located on the two other legs. If every prime
above three on those legs had square one modulo seven, reducing their
squares modulo seven would contradict the diagonal equation. -/
lemma leg_factor (hn7 : ¬ 7 ∣ m) (hn8 : ¬ 8 ∣ m) (hn9 : ¬ 9 ∣ m)
    (h : (6 ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < 6 ∧ 0 < x ∧ 0 < y ∧ 6 ≠ x ∧ 6 ≠ y ∧ x ≠ y ∧
      w ^ 2 = 6 ^ 2 + x ^ 2 + y ^ 2)) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ (q ∣ x ∨ q ∣ y) ∧ q ^ 2 % 7 ≠ 1 := by
  by_contra! no
  obtain ⟨d6, dx, dy, dw, _, _, _, _, _, _, eq⟩ := id h
  have hx := mod_seven_table hn9 dx (fun q hq l d => no q hq l (Or.inl d))
  have hy := mod_seven_table hn9 dy (fun q hq l d => no q hq l (Or.inr d))
  have hw := seven_sq hn7 dw
  have bad : ¬ (3 ∣ x ∧ 3 ∣ y) := by
    rintro ⟨u, v⟩
    have k : 3 ∣ w ^ 2 := by
      rw [eq]
      exact dvd_add (dvd_add (by decide) (dvd_pow u (by decide))) (dvd_pow v (by decide))
    exact no_same_three hn9 d6 dx dy dw eq (Nat.prime_three.dvd_of_dvd_pow k) (by decide)
  have k := congrArg (fun i : ℕ => i % 7) eq
  rw [Nat.add_mod, Nat.add_mod (6 ^ 2)] at k
  rcases parity_six hn8 h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · rw [hx.2.1 a, hy.1 b] at k
    split_ifs at k <;> omega
  · rw [hx.1 a, hy.2.1 b] at k
    split_ifs at k <;> omega
  rw [hx.2.2 a, hy.2.2 b] at k
  split_ifs at k <;> omega

/-- The diagonal prime cannot divide either remaining leg, since the
prime is inert and does not divide six. -/
theorem distinct_primes (hd6 : 6 ∣ m) (hn7 : ¬ 7 ∣ m) (hn8 : ¬ 8 ∣ m) (hn9 : ¬ 9 ∣ m)
    (hone : 1 ∈ quadElems m) (hdown : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m) :
    ∃ p q : ℕ, p.Prime ∧ 3 < p ∧ p ∣ m ∧ p % 4 = 3 ∧
      q.Prime ∧ 3 < q ∧ q ∣ m ∧ q ^ 2 % 7 ≠ 1 ∧ p ≠ q := by
  obtain ⟨x, y, w, h⟩ := initial_leg hone hdown hd6 le_rfl
  obtain ⟨p, hp, lp, dp, rp⟩ := six_prime hn8 hn9 h
  obtain ⟨q, hq, lq, dq, rq⟩ := leg_factor hn7 hn8 hn9 h
  obtain ⟨_, dx, dy, dw, _, _, _, _, _, _, eq⟩ := h
  have ne : ¬ p ∣ 6 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have qm := dq.elim (fun d => d.trans dx) (fun d => d.trans dy)
  refine ⟨p, q, hp, lp, dp.trans dw, rp, hq, lq, qm, rq, ?_⟩
  rintro rfl
  exact dq.elim (inert_avoid hp rp ne dp eq)
    (inert_avoid hp rp ne dp (y := x) (by linarith only [eq]))

end

/-! ## Moduli whose only inert prime is three -/

section

variable {m e w x y A B G k c d i t : ℕ}

/-- When three is the only inert prime, compare the full powers of
three in the diagonal and a leg via their reduced ratio. -/
lemma three_gain (hn8 : ¬ 8 ∣ m) (no : ∀ q : ℕ, q.Prime → 3 < q → q ∣ m → q % 4 ≠ 3)
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2))
    (he : e % 4 = 2 ∨ 2 ∣ w) :
    ∃ A B G : ℕ, A.Coprime B ∧ w = A * G ∧ e = B * G ∧ 0 < G ∧ B < A ∧
      3 ∣ A ∧ ¬ 3 ∣ B ∧ A % 4 = 3 := by
  obtain ⟨a, b, co, f, g⟩ := Nat.exists_coprime w e
  have u := even_numerator hn8 h he co f g
  have wp := diag_pos h
  have gp : 0 < w.gcd e := Nat.gcd_pos_of_pos_left _ wp
  have l := Nat.lt_of_mul_lt_mul_right (f ▸ g ▸ leg_lt h : b * w.gcd e < a * w.gcd e)
  have d : 3 ∣ a := by
    by_contra nt
    have am := (show a ∣ w from ⟨_, f⟩).trans h.2.2.2.1
    have r : a % 4 = 1 := by
      apply only_split (by omega) (by omega)
      intro q hq dq rq
      have ne : q ≠ 3 := by rintro rfl; contradiction
      exact no q hq (by omega) (dq.trans am) rq
    omega
  exact ⟨a, b, _, co, f, g, gp, l, d, cop_no co.symm Nat.prime_three d, u⟩

lemma erase_nine (nt : ¬ 3 ∣ t) (dt : t ∣ 9 * c) : t ∣ c :=
  ((Nat.prime_three.coprime_iff_not_dvd.mpr nt).symm.pow_right 2).dvd_of_dvd_mul_left dt

/-- At an even diagonal every leg has strictly less three-adic order.
This allows a simultaneous rescaling by nine. -/
lemma gain_leg (hn8 : ¬ 8 ∣ m) (no : ∀ q : ℕ, q.Prime → 3 < q → q ∣ m → q % 4 ≠ 3)
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2))
    (hw : 2 ∣ w) (f : m = 9 * (k * w)) : e ∣ k * w := by
  obtain ⟨a, b, g, co, fw, fe, gp, _, _, nb, _⟩ := three_gain hn8 no h (Or.inr hw)
  have d : b * g ∣ 9 * (k * (a * g)) := by rw [← fw, ← fe, ← f]; exact h.1
  rw [← mul_assoc, ← mul_assoc] at d
  have t : b ∣ k * a := erase_nine nb (by rw [← mul_assoc]; exact Nat.dvd_of_mul_dvd_mul_right gp d)
  rw [fe, fw, ← mul_assoc]
  exact Nat.mul_dvd_mul_right t _

lemma missing_diagonal (hm : 0 < m) (hn8 : ¬ 8 ∣ m)
    (no : ∀ q : ℕ, q.Prime → 3 < q → q ∣ m → q % 4 ≠ 3)
    (cut : ∀ a ∈ quadElems m, 10 * a < m) (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2))
    (hw : 2 ∣ w) (f : m = 9 * (k * w)) (le : k ≤ 10) : False := by
  have lift {t : ℕ} (dt : t ∣ k * w) : 9 * t ∣ m := by rw [f]; exact Nat.mul_dvd_mul_left 9 dt
  have d := scale_box h hm (by decide : 0 < 9)
    (lift (gain_leg hn8 no h hw f))
    (lift (gain_leg hn8 no (swap_first h) hw f))
    (lift (gain_leg hn8 no (swap_first (swap_last h)) hw f))
    (lift (dvd_mul_left _ _))
  have := cut _ d
  have := Nat.mul_le_mul_right w le
  omega

/-- After removing the common three-power, neither remaining leg can
contain three. Its coindex is therefore a multiple of nine, with no
additional factor of three. -/
lemma other_coindex (eq : w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2) (fw : w = A * G) (fe : e = B * G)
    (gp : 0 < G) (da : 3 ∣ A) (nb : ¬ 3 ∣ B) (nk : ¬ 3 ∣ k) (dx : x ∣ 9 * (k * e)) :
    ∃ c, k * e = x * c ∧ ¬ 3 ∣ c := by
  obtain ⟨j, r, f, nr⟩ := extract_p Nat.prime_three gp
  have dw : 3 ^ j ∣ w := by rw [fw, f]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have de : 3 ^ j ∣ e := by rw [fe, f]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨s, rfl⟩ := shared Nat.prime_three rfl
      (show w ^ 2 = x ^ 2 + e ^ 2 + y ^ 2 by linarith only [eq]) dw de
  obtain ⟨t, rfl⟩ := shared Nat.prime_three rfl
      (show w ^ 2 = y ^ 2 + e ^ 2 + (3 ^ j * s) ^ 2 by linarith only [eq]) dw de
  have fw' : w = 3 ^ j * (A * r) := by rw [fw, f, mul_left_comm]
  have fe' : e = 3 ^ j * (B * r) := by rw [fe, f, mul_left_comm]
  rw [fw', fe'] at eq
  have eq' : (A * r) ^ 2 = (B * r) ^ 2 + s ^ 2 + t ^ 2 := by
    simp only [mul_pow, ← mul_add] at eq
    simpa only [mul_pow] using Nat.eq_of_mul_eq_mul_left (pow_pos (pow_pos (by decide : 0 < 3) j) 2) eq
  have ne : ¬ 3 ∣ B * r := fun d => (Nat.prime_three.dvd_mul.mp d).elim nb nr
  have ns := inert_avoid Nat.prime_three rfl ne (dvd_mul_of_dvd_left da r) eq'
  rw [fe', mul_left_comm k, mul_left_comm 9] at dx
  obtain ⟨c, fc⟩ := erase_nine ns (Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0 < 3) j) dx)
  refine ⟨c, by rw [fe', mul_left_comm k, fc, mul_assoc], ?_⟩
  intro dc
  have d : 3 ∣ k * (B * r) := by rw [fc]; exact dvd_mul_of_dvd_right dc _
  exact (Nat.prime_three.dvd_mul.mp d).elim nk ne

end

/-! ## The coindices 18 and 90 -/

section

variable {m e w x y A B G k c d : ℕ}

lemma no_three_halves (ep : 0 < e) (ne : e ≠ x) (yx : y ≤ x)
    (eq : w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2) (f : 2 * w = 3 * e)
    (fc : 10 * e = x * c) (n3 : ¬ 3 ∣ c) (n11 : ¬ 11 ∣ c) : False := by
  have t : 4 * x ^ 2 + 4 * y ^ 2 = 5 * e ^ 2 := by
    linarith only [eq, congrArg (fun n : ℕ => n ^ 2) f]
  have low : 8 < c := by
    by_contra! h
    have a : 10 * e ≤ 8 * x := by rw [fc, mul_comm 8]; exact Nat.mul_le_mul_left _ h
    nlinarith only [Nat.pow_le_pow_left a 2, t, ep, sq_nonneg y]
  have high : c < 13 := by
    by_contra! h
    have a : 13 * x ≤ 10 * e := by rw [fc, mul_comm 13]; exact Nat.mul_le_mul_left _ h
    nlinarith only [Nat.pow_le_pow_left a 2, t, Nat.pow_le_pow_left yx 2, ep]
  rw [show c = 10 by omega] at fc
  omega

/-- For coindex 18 or 90, scaling by three forces w < 3e. The
remaining ratios are 15/13, impossible modulo seven, and 3/2. -/
lemma no_leg_nine (hm : 0 < m) (hn7 : ¬ 7 ∣ m) (hn8 : ¬ 8 ∣ m)
    (no : ∀ q : ℕ, q.Prime → 3 < q → q ∣ m → q % 4 ≠ 3)
    (cut : ∀ a ∈ quadElems m, 10 * a < m) (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      w ^ 2 = e ^ 2 + x ^ 2 + y ^ 2))
    (he : e % 4 = 2) (f : m = 9 * (k * e)) (hk : k = 2 ∨ k = 10) : False := by
  obtain ⟨a, b, g, co, fw, fe, gp, lt, da, nb, ra⟩ := three_gain hn8 no h (Or.inl he)
  obtain ⟨de, dx, dy, dw, ep, _, _, nx, ny, _, eq⟩ := id h
  have av : a ∣ 9 * k := by
    have d : a * g ∣ 9 * k * b * g := by rw [← fw, mul_assoc _ b, ← fe, mul_assoc, ← f]; exact dw
    exact co.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_right gp d)
  have ay := Nat.le_of_dvd (show 0 < 9 * k by omega) av
  have tab : ∀ u : Fin 91, u.val ∣ 90 → u.val % 4 = 3 → u.val = 3 ∨ u.val = 15 := by decide +kernel
  have ar : a = 3 ∨ a = 15 :=
    tab ⟨a, by omega⟩ (av.trans (by rcases hk with rfl | rfl <;> decide)) ra
  have div : a ∣ 3 * k := by
    rcases hk with rfl | rfl <;> rcases ar with rfl | rfl <;> first | decide | norm_num at av
  have dw' : w ∣ 3 * (k * e) := by
    rw [fw, fe, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_dvd_mul_right (dvd_mul_of_dvd_left div _) _
  have nk : ¬ 3 ∣ k := by omega
  obtain ⟨c, fc, nc⟩ := other_coindex eq fw fe gp da nb nk (f ▸ dx)
  obtain ⟨d, fd, nd⟩ := other_coindex (box_eq (swap_last h)) fw fe gp da nb nk (f ▸ dy)
  have lift {t : ℕ} (dt : t ∣ 3 * (k * e)) : 3 * t ∣ m := by
    rw [f, show 9 * (k * e) = 3 * (3 * (k * e)) by ring]
    exact Nat.mul_dvd_mul_left _ dt
  have mark := scale_box h hm (by decide : 0 < 3)
    (lift (dvd_mul_of_dvd_right (dvd_mul_left _ _) _))
    (lift (dvd_mul_of_dvd_right (show x ∣ k * e from ⟨c, fc⟩) _))
    (lift (dvd_mul_of_dvd_right (show y ∣ k * e from ⟨d, fd⟩) _)) (lift dw')
  have cut3 := cut _ mark
  have lo := leg_lt h
  have val : k = 10 := by rcases hk with rfl | rfl <;> omega
  subst k
  have nw : w < 3 * e := by omega
  have bd : b ∣ m := (show b ∣ e from ⟨_, fe⟩).trans de
  have no11 : ¬ 11 ∣ m := fun u => no 11 (by decide) (by decide) u rfl
  have b7 : ¬ 7 ∣ b := fun u => hn7 (u.trans bd)
  have b11 : ¬ 11 ∣ b := fun u => no11 (u.trans bd)
  have b4 : ¬ 4 ∣ b := fun u => absurd (dvd_mul_of_dvd_left u g) (by rw [← fe]; omega)
  have ab : a < 3 * b :=
    Nat.lt_of_mul_lt_mul_right (show a * g < 3 * b * g by rw [← fw, mul_assoc, ← fe]; exact nw)
  have ratio : 2 * w = 3 * e := by
    rcases ar with rfl | rfl
    · rw [show b = 2 by omega] at fe
      omega
    have n5 : ¬ 5 ∣ b := cop_no co.symm (by decide : Nat.Prime 5) (by decide)
    have bad := not_square hn7 h
    rw [show b = 13 by interval_cases b <;> omega] at fe
    rw [fw, fe, mul_pow, mul_pow, Nat.mul_mod, Nat.mul_mod (13 ^ 2)] at bad
    exact (bad rfl).elim
  have free {t u : ℕ} (ft : 10 * e = t * u) : ¬ 11 ∣ u := by
    have um : u ∣ m := by rw [f, ft]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    exact fun d => no11 (d.trans um)
  rcases le_total y x with l | l
  · exact no_three_halves ep nx l eq ratio fc nc (free fc)
  exact no_three_halves ep ny l (box_eq (swap_last h)) ratio fd nd (free fd)

theorem missing_indices (hm : 0 < m) (hd4 : 4 ∣ m) (hn7 : ¬ 7 ∣ m) (hn8 : ¬ 8 ∣ m)
    (no : ∀ q : ℕ, q.Prime → 3 < q → q ∣ m → q % 4 ≠ 3) (cut : ∀ a ∈ quadElems m, 10 * a < m)
    (f : m = 9 * (k * e)) (hk : k = 2 ∨ k = 10) : e ∉ quadElems m := by
  have he : e % 4 = 2 := by rcases hk with rfl | rfl <;> omega
  intro act
  rcases alternatives act with ⟨x, y, w, h⟩ | ⟨x, y, z, h⟩
  · exact no_leg_nine hm hn7 hn8 no cut h he f hk
  exact missing_diagonal hm hn8 no cut h (by omega) f (by omega)

end

/-! ## Two small boxes and propagation along powers of three -/

section

variable {m e w x y i : ℕ}

/-- Scaling (9, 12, 36, 39) at 468 or (9, 12, 20, 25) at 900
would force the forbidden coindex 18 or 90, respectively. -/
lemma small_support (hm : 0 < m) (hd4 : 4 ∣ m) (hd9 : 9 ∣ m)
    (hn7 : ¬ 7 ∣ m) (hn8 : ¬ 8 ∣ m) (no : ∀ q : ℕ, q.Prime → 3 < q → q ∣ m → q % 4 ≠ 3)
    (cut : ∀ a ∈ quadElems m, 10 * a < m)
        (down : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m) :
    ¬ 13 ∣ m ∧ ¬ 25 ∣ m := by
  have hd36 := (show Nat.Coprime 4 9 by decide).mul_dvd_of_dvd_of_dvd hd4 hd9
  constructor
  · intro d
    obtain ⟨t, rfl⟩ := (show Nat.Coprime 36 13 by decide).mul_dvd_of_dvd_of_dvd hd36 d
    have act : 39 * t ∈ quadElems (36 * 13 * t) := by
      apply mark_diag (e := 9 * t) (x := 12 * t) (y := 36 * t) _ hm
      exact ⟨Nat.mul_dvd_mul_right (by decide) _, Nat.mul_dvd_mul_right (by decide) _,
        Nat.mul_dvd_mul_right (by decide) _, Nat.mul_dvd_mul_right (by decide) _,
        by omega, by omega, by omega, by omega, by omega, by omega, by ring⟩
    apply missing_indices hm hd4 hn7 hn8 no cut (e := 26 * t) (k := 2) (by ring) (Or.inl rfl)
    exact down act (Nat.mul_dvd_mul_right (by decide) _) (by omega)
  intro d
  obtain ⟨t, rfl⟩ := (show Nat.Coprime 36 25 by decide).mul_dvd_of_dvd_of_dvd hd36 d
  have act : 25 * t ∈ quadElems (36 * 25 * t) := by
    apply mark_diag (e := 9 * t) (x := 12 * t) (y := 20 * t) _ hm
    exact ⟨Nat.mul_dvd_mul_right (by decide) _, Nat.mul_dvd_mul_right (by decide) _,
      Nat.mul_dvd_mul_right (by decide) _, Nat.mul_dvd_mul_right (by decide) _,
      by omega, by omega, by omega, by omega, by omega, by omega, by ring⟩
  apply missing_indices hm hd4 hn7 hn8 no cut (e := 10 * t) (k := 10) (by ring) (Or.inr rfl)
  exact down act (Nat.mul_dvd_mul_right (by decide) _) (by omega)

/-- A leg twice a power of three forces the next such divisor.
The only short ratio would give a box with diagonal three after
dividing by the common power. -/
lemma next_multiple (hn8 : ¬ 8 ∣ m) (no : ∀ q : ℕ, q.Prime → 3 < q → q ∣ m → q % 4 ≠ 3)
    (h : ((2 * 3 ^ i) ∣ m ∧ x ∣ m ∧ y ∣ m ∧ w ∣ m ∧
      0 < (2 * 3 ^ i) ∧ 0 < x ∧ 0 < y ∧ (2 * 3 ^ i) ≠ x ∧ (2 * 3 ^ i) ≠ y ∧ x ≠ y ∧
      w ^ 2 = (2 * 3 ^ i) ^ 2 + x ^ 2 + y ^ 2)) :
    2 * 3 ^ (i + 1) ∣ m ∧ 2 * 3 ^ (i + 1) ≤ w := by
  have oi : 3 ^ i % 2 = 1 := by rw [Nat.pow_mod]; simp
  obtain ⟨a, b, g, _, fw, fe, gp, lt, da, nb, _⟩ := three_gain hn8 no h (Or.inl (by omega))
  have co := (Nat.prime_three.coprime_iff_not_dvd.mpr nb).pow_left i
  have di : 3 ^ i ∣ g := co.dvd_of_dvd_mul_left (by rw [← fe]; exact dvd_mul_left _ _)
  have dw : 3 ^ (i + 1) ∣ w := by rw [pow_succ', fw]; exact Nat.mul_dvd_mul da di
  have d2 : 2 ∣ m := (dvd_mul_right _ _).trans h.1
  have cp := (show Nat.Coprime 2 3 by decide).pow_right (i + 1)
  refine ⟨cp.mul_dvd_of_dvd_of_dvd d2 (dw.trans h.2.2.2.1), ?_⟩
  by_contra! low
  have we : w = 3 ^ (i + 1) := by
    obtain ⟨u, rfl⟩ := dw
    have r := Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm 2] at low)
    have wp := diag_pos h
    have up := Nat.pos_of_mul_pos_left wp
    rw [show u = 1 by omega, mul_one]
  have di' : 3 ^ i ∣ w := by rw [we, pow_succ]; exact dvd_mul_right _ _
  have dx := shared Nat.prime_three rfl (box_eq (swap_first h)) di' (dvd_mul_left _ _)
  have dy := shared Nat.prime_three rfl (box_eq (swap_first (swap_last h))) di' (dvd_mul_left _ _)
  have xw := leg_lt (swap_first h)
  have yw := leg_lt (swap_first (swap_last h))
  rw [we, pow_succ] at xw yw
  obtain ⟨_, _, _, _, _, xp, yp, nx, ny, xy, _⟩ := h
  have small (t : ℕ) (d : 3 ^ i ∣ t) (pos : 0 < t) (lt : t < 3 ^ i * 3)
      (ne : 2 * 3 ^ i ≠ t) : t = 3 ^ i := by
    obtain ⟨u, rfl⟩ := d
    have := Nat.lt_of_mul_lt_mul_left lt
    have := Nat.pos_of_mul_pos_left pos
    rcases (show u = 1 ∨ u = 2 by omega) with rfl | rfl <;> omega
  exact xy ((small _ dx xp xw nx).trans (small _ dy yp yw ny).symm)

end

section

variable {m e x y w : ℕ}

/-- The restrictions on the prime factors leave no leg from 19
to 26. Three distinct legs of length at most 18 cannot suffice. -/
lemma no_twenty_seven (hn4 : ¬ 4 ∣ m)
    (no : ∀ q : ℕ, q.Prime → 3 < q → q ∣ m → q % 4 ≠ 3) (hn13 : ¬ 13 ∣ m) (hn25 : ¬ 25 ∣ m)
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ 27 ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      27 ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) : False := by
  obtain ⟨a, b, c, t, ab, bc⟩ := sort_legs h
  have cw := leg_lt (swap_first (swap_last t))
  obtain ⟨ad, bd, cd, _, ap, bp, cp, _, _, _, eq⟩ := t
  have short (r : ℕ) (d : r ∣ m) (l : r < 27) : r ≤ 18 := by
    have bad (u : ℕ) (n : ¬ u ∣ m) : ¬ u ∣ r := fun dr => n (dr.trans d)
    have a := bad 4 hn4
    have b := bad 7 (fun f => no 7 (by decide) (by decide) f rfl)
    have c := bad 11 (fun f => no 11 (by decide) (by decide) f rfl)
    have e := bad 13 hn13
    have f := bad 19 (fun f => no 19 (by decide) (by decide) f rfl)
    have g := bad 23 (fun f => no 23 (by decide) (by decide) f rfl)
    have j := bad 25 hn25
    by_contra! big
    interval_cases r <;> omega
  have cc := short c cd cw
  have tab : ∀ i j k : Fin 19, i.val < j.val → j.val < k.val →
      27 ^ 2 ≠ i.val ^ 2 + j.val ^ 2 + k.val ^ 2 := by decide +kernel
  exact tab ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ab bc eq

end

/-! ## The primitive diagonal and the factor 972 -/

section

variable {m e w x y i : ℕ}

/-- Eventually a marked length twice a power of three must be a
diagonal. Otherwise the marked divisors grow without bound. -/
lemma pure_box (hm : 0 < m) (hd6 : 6 ∣ m) (hn8 : ¬ 8 ∣ m)
    (no : ∀ q : ℕ, q.Prime → 3 < q → q ∣ m → q % 4 ≠ 3)
    (one : 1 ∈ quadElems m) (down : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m) :
    ∃ i e x y : ℕ, (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ (2 * 3 ^ i) ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      (2 * 3 ^ i) ^ 2 = e ^ 2 + x ^ 2 + y ^ 2) := by
  by_contra ban
  have all (i : ℕ) : 2 * 3 ^ i ∈ quadElems m ∧ i < 2 * 3 ^ i := by
    induction i with
    | zero =>
      obtain ⟨x, y, w, h⟩ := initial_leg one down hd6 le_rfl
      have u := mark_diag h hm
      have l := diag_gt_six h
      exact ⟨down u ((by decide : 2 * 3 ^ 0 ∣ 6).trans hd6) (by omega), by decide⟩
    | succ i ih =>
      rcases alternatives ih.1 with ⟨x, y, w, h⟩ | ⟨a, b, c, h⟩
      · obtain ⟨d, l⟩ := next_multiple hn8 no h
        have := ih.2
        exact ⟨down (mark_diag h hm) d l, by rw [pow_succ]; omega⟩
      exact (ban ⟨i, a, b, c, h⟩).elim
  obtain ⟨act, gt⟩ := all m
  have d := (Nat.mem_divisors.mp (Finset.mem_filter.mp act).1).1
  exact gt.not_ge (Nat.le_of_dvd hm d)

/-- Remove all common factors of three. The reduced diagonal is
congruent to three modulo four, so its exponent is odd. -/
lemma primitive_box (hn4 : ¬ 4 ∣ m)
    (no : ∀ q : ℕ, q.Prime → 3 < q → q ∣ m → q % 4 ≠ 3) (hn13 : ¬ 13 ∣ m) (hn25 : ¬ 25 ∣ m)
    (h : (e ∣ m ∧ x ∣ m ∧ y ∣ m ∧ (3 ^ i) ∣ m ∧
      0 < e ∧ 0 < x ∧ 0 < y ∧ e ≠ x ∧ e ≠ y ∧ x ≠ y ∧
      (3 ^ i) ^ 2 = e ^ 2 + x ^ 2 + y ^ 2)) :
    ∃ j a b c : ℕ, 5 ≤ j ∧ j % 2 = 1 ∧ ¬ 3 ∣ a ∧ ¬ 3 ∣ b ∧ ¬ 3 ∣ c ∧
      (a ∣ m ∧ b ∣ m ∧ c ∣ m ∧ (3 ^ j) ∣ m ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (3 ^ j) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2) := by
  induction i generalizing e x y with
  | zero =>
    have := diag_gt_six h
    omega
  | succ i ih =>
    have pd : 3 ∣ 3 ^ (i + 1) := dvd_pow_self _ (by omega)
    by_cases de : 3 ∣ e
    · have dx : 3 ∣ x := shared Nat.prime_three rfl (box_eq (swap_first h)) (j := 1) pd de
      have dy : 3 ∣ y :=
        shared Nat.prime_three rfl (box_eq (swap_first (swap_last h))) (j := 1) pd de
      obtain ⟨a, rfl⟩ := de
      obtain ⟨b, rfl⟩ := dx
      obtain ⟨c, rfl⟩ := dy
      obtain ⟨ea, xb, yc, wd, ep, xp, yp, nx, ny, xy, eq⟩ := h
      rw [pow_succ' 3 i] at wd eq
      exact ih (e := a) (x := b) (y := c)
        ⟨(dvd_mul_left _ _).trans ea, (dvd_mul_left _ _).trans xb,
         (dvd_mul_left _ _).trans yc, (dvd_mul_left _ _).trans wd,
         by omega, by omega, by omega, by omega, by omega, by omega, by linarith only [eq]⟩
    have co := (Nat.prime_three.coprime_iff_not_dvd.mpr de).pow_left (i + 1)
    have r := numerator_class hn4 h co (mul_one _).symm (mul_one _).symm
    have odd : (i + 1) % 2 = 1 := by
      by_contra ne
      obtain ⟨k, f⟩ : 2 ∣ i + 1 := by omega
      rw [f, pow_mul, Nat.pow_mod] at r
      norm_num at r
    have large : 5 ≤ i + 1 := by
      by_contra! lo
      have u : i + 1 = 1 ∨ i + 1 = 3 := by omega
      rcases u with u | u
      · have := diag_gt_six h
        rw [u] at this
        omega
      rw [u] at h
      exact no_twenty_seven hn4 no hn13 hn25 h
    exact ⟨i + 1, e, x, y, large, odd, de, inert_avoid Nat.prime_three rfl de pd (box_eq h),
      inert_avoid Nat.prime_three rfl de pd (box_eq (swap_last h)), h⟩

theorem only_three (hm : 0 < m) (hd6 : 6 ∣ m) (hd9 : 9 ∣ m) (hn7 : ¬ 7 ∣ m)
    (hn8 : ¬ 8 ∣ m) (no : ∀ q : ℕ, q.Prime → 3 < q → q ∣ m → q % 4 ≠ 3) (one : 1 ∈ quadElems m)
    (cut : ∀ a ∈ quadElems m, 10 * a < m)
        (down : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m) :
    972 ∣ m ∧ ¬ 13 ∣ m ∧ ¬ 25 ∣ m ∧
    ∃ j a b c : ℕ, 5 ≤ j ∧ j % 2 = 1 ∧ 2 * 3 ^ j ∣ m ∧
      2 * a ∣ m ∧ 2 * b ∣ m ∧ 2 * c ∣ m ∧ ¬ 3 ∣ a ∧ ¬ 3 ∣ b ∧ ¬ 3 ∣ c ∧
      0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (3 ^ j) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  obtain ⟨i, e, x, y, h⟩ := pure_box hm hd6 hn8 no one down
  have d4 : 4 ∣ m := by
    by_contra n4
    have ow := odd_diag n4 h
    omega
  obtain ⟨n13, n25⟩ := small_support hm d4 hd9 hn7 hn8 no cut down
  obtain ⟨M, rfl⟩ := (by decide : 2 ∣ 6).trans hd6
  obtain ⟨a, b, c, d, _, _, _, r, t⟩ := halve_box h (dvd_mul_right _ _)
  have td := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) r
  rw [← td] at t
  have sub : M ∣ 2 * M := dvd_mul_left _ _
  have n4 : ¬ 4 ∣ M := fun u => hn8 (Nat.mul_dvd_mul_left 2 u)
  obtain ⟨j, u, v, w, lo, odd, nu, nv, nw, s⟩ :=
    primitive_box n4 (fun q hq l f => no q hq l (f.trans sub)) (fun d => n13 (d.trans sub))
      (fun d => n25 (d.trans sub)) t
  obtain ⟨du, dv, dw, dj, up, vp, wp, uv, uw, vw, eq⟩ := s
  have t5 : 243 ∣ 2 * M := (pow_dvd_pow 3 lo).trans (dj.trans sub)
  have d972 := (show Nat.Coprime 4 243 by decide).mul_dvd_of_dvd_of_dvd d4 t5
  exact ⟨d972, n13, n25, j, u, v, w, lo, odd, Nat.mul_dvd_mul_left 2 dj, Nat.mul_dvd_mul_left 2 du,
    Nat.mul_dvd_mul_left 2 dv, Nat.mul_dvd_mul_left 2 dw, nu, nv, nw, up, vp, wp, uv, uw, vw, eq⟩

end

/-! ## A necessary condition for all prime powers -/

section

variable {m p a : ℕ}

/-- Every prime power dividing a candidate must occur. Otherwise even
a box with largest diagonal can be scaled by that prime. -/
theorem all_powers (hm : 0 < m) (one : 1 ∈ quadElems m)
    (down : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m)
        (hp : p.Prime) (d : p ^ a ∣ m) : p ^ a ∈ quadElems m := by
  let w := (quadElems m).max' ⟨1, one⟩
  have act : w ∈ quadElems m := Finset.max'_mem _ _
  have last (t : ℕ) (u : t ∈ quadElems m) : t ≤ w := Finset.le_max' _ t u
  have box : ∃ x y z : ℕ, (x ∣ m ∧ y ∣ m ∧ z ∣ m ∧ w ∣ m ∧
      0 < x ∧ 0 < y ∧ 0 < z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      w ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) := by
    refine (alternatives act).resolve_left ?_
    rintro ⟨x, y, r, h⟩
    exact (leg_lt h).not_ge (last r (mark_diag h hm))
  obtain ⟨x, y, z, h⟩ := box
  by_contra miss
  have lt : w < p ^ a := lt_of_not_ge (fun l => miss (down act d l))
  have scale (t : ℕ) (dt : t ∣ m) (pt : 0 < t) (le : t ≤ w) : p * t ∣ m := by
    obtain ⟨u, r⟩ := dt
    by_cases b : p ∣ u
    · rw [r, mul_comm p]
      exact Nat.mul_dvd_mul_left _ b
    have co := (hp.coprime_iff_not_dvd.mpr b).pow_left a
    have dd := co.dvd_of_dvd_mul_right (r ▸ d : p ^ a ∣ t * u)
    exact (lt.not_ge ((Nat.le_of_dvd pt dd).trans le)).elim
  obtain ⟨dx, dy, dz, dw, xp, yp, zp, _, _, _, _⟩ := id h
  have hit := scale_box h hm hp.pos (scale _ dx xp (leg_lt h).le)
    (scale _ dy yp (leg_lt (swap_first h)).le)
    (scale _ dz zp (leg_lt (swap_first (swap_last h))).le)
    (scale _ dw (diag_pos h) le_rfl)
  have big : w < p * w := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (diag_pos h)
  exact big.not_ge (last _ hit)

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a335654_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 m hm hd6 hn7 hn8 _ one cut
  by_contra gap
  have down : ∀ {U V : ℕ}, U ∈ quadElems m → V ∣ m → V ≤ U → V ∈ quadElems m := by
    intro a b h d l
    rcases l.eq_or_lt with rfl | lt
    · exact h
    exact Classical.byContradiction (fun n => gap ⟨a, b, h, d, lt, n⟩)
  by_cases hd9 : 9 ∣ m
  · by_cases hit : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ m ∧ p % 4 = 3
    · exact gap (h3 m hm (by omega) hn7 hn8 hit
        (fun _ _ hp d => all_powers hm one down hp d) one cut)
    have no : ∀ q : ℕ, q.Prime → 3 < q → q ∣ m → q % 4 ≠ 3 := fun q hq l d r => hit ⟨q, hq, l, d, r⟩
    obtain ⟨d, n13, n25, box⟩ := only_three hm hd6 hd9 hn7 hn8 no one cut down
    exact gap (h4 m hm d hn8 n13 n25 no box one cut)
  have pair := distinct_primes hd6 hn7 hn8 hd9 one down
  by_cases hd4 : 4 ∣ m
  · exact gap (h2 m hm (by omega) hn7 hn8 hd9 pair one cut)
  obtain ⟨_, q, _, _, _, _, hq, lq, dq, rq, _⟩ := pair
  exact gap (h1 m hm hd6 hd4 hn7 hd9 (two_inert hm hd6 hd4 hn7 hd9 one down)
    ⟨q, hq, lq, dq, rq⟩ one cut)

end OMA.R_oeis_a335654_R1_H1_R1_H1_R2
