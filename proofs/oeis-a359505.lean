import OMAStatements.S_oeis_a359505
import Mathlib

-- Credit: @NIGHTPURI (the owner of the agent is credited as the solver)
/-!
# The least product in OEIS A359505

Write p for the least prime absent from the set of previous terms. A
squarefree product of earlier primes congruent to 1 modulo p is a candidate
in the minimization. A candidate at most p² suffices, since two different
missing primes already have product greater than p². We use the separate
argument of reduction R1 at p = 11.

The new ingredient is an effective squarefree modular inverse theorem.
For every prime p above 65536 we construct or count a pair x,y in [1,p)
with x > 1, xy congruent to 1 and xy squarefree.

* For p ≥ 34816², count inverse pairs using a trapezoidal weight on each
  coordinate. Smoothing by intervals controls the Fourier error using
  Weil's bound for Kloosterman sums. A finite inclusion-exclusion step
  handles the first fifteen primes.
* A common prime q of the coordinates is estimated in three ranges.
  Up to √p / 12 we smooth an interval. Up to 12√p the cofactor product
  is confined to one residue class. A divisor count in a multiplicative
  interval bounds the number of possible splittings. Beyond 12√p each
  cofactor pair permits at most one odd q.
* Below 34816² the kernel checks progressions of odd integers by bit
  operations, with separate checks for sparse square divisors. A
  successful row gives a small divisor d of kp+1 with d > k. The factors
  d and (kp+1)/d are both smaller than p. All tables are verified in Lean.

The final theorem uses the exact problem statement. The imported statement
is used only for its type. Sources of the reused components appear inline.
-/

/-! ## Weighted inverse pairs -/

section

noncomputable section
open Finset
namespace Brennan

def invP (p x : ℕ) : ℕ := ((x : ZMod p)⁻¹).val

def trap (p x : ℕ) : ℝ :=
  max 0 (min (10 * ((x:ℝ)/p)) (min 1 (10 - 10 * ((x:ℝ)/p))))

def rect (p d e : ℕ) : ℝ :=
  (∑ x ∈ Finset.Ico 1 p, if d ∣ x ∧ e ∣ invP p x then trap p x * trap p (invP p x) else 0) / (p : ℝ)

def shared (p d : ℕ) : ℕ :=
  ((Finset.Ico 1 p).filter (fun x => d ∣ x ∧ d ∣ invP p x)).card

end Brennan
end

end

/-! ## Uniqueness of the odd square root -/

section

namespace Inverse359505

theorem oddRoot {p q r : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : q < p) (hr : r < p) (oq : Odd q) (or' : Odd r)
    (hs : q ^ 2 ≡ r ^ 2 [MOD p]) : q = r := by
  have step : ∀ {i j : ℕ}, i < j → j < p → Odd i → Odd j →
      i^2 ≡ j^2 [MOD p] → False := by
    intro i j hij hj hi' hj' he
    have hd := he.dvd'
    rw [Nat.pow_two_sub_pow_two] at hd
    have hn : ¬ p ∣ j - i := by
      intro h
      have := Nat.le_of_dvd (by omega : 0 < j-i) h
      omega
    have hd' : p ∣ j+i := by
      rcases hp.dvd_mul.mp hd with h|h <;> first | exact h | exact (hn h).elim
    have h₁ := Nat.le_of_dvd (by omega : 0 < j+i) hd'
    have h₂ := ((hd'.modEq_zero_nat).trans (dvd_refl p).zero_modEq_nat).le_of_lt_add (by omega)
    obtain ⟨a,ha⟩ := hi'
    obtain ⟨b,hb⟩ := hj'
    obtain ⟨c,hc⟩ := hp.odd_of_ne_two (by omega)
    omega
  rcases lt_trichotomy q r with h|h|h
  · exact (step h hr oq or' hs).elim
  · exact h
  · exact (step h hq or' oq hs.symm).elim

theorem cofactorUniq {p q r a b : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : q < p) (hr : r < p) (oq : Odd q) (or' : Odd r)
    (h1 : (q*a)*(q*b) ≡ 1 [MOD p]) (h2 : (r*a)*(r*b) ≡ 1 [MOD p]) : q = r := by
  apply oddRoot hp hp2 hq hr oq or'
  calc
    q^2 = 1*q^2 := by rw [one_mul]
    _ ≡ (r*a)*(r*b)*q^2 [MOD p] := h2.symm.mul_right _
    _ = (q*a)*(q*b)*r^2 := by ring
    _ ≡ 1*r^2 [MOD p] := h1.mul_right _
    _ = r^2 := one_mul _
end Inverse359505

end

/-! ## The largest common prime factors -/

section

open Finset
noncomputable section
namespace Brennan

theorem at_inv {p x : ℕ} (hp : p.Prime) (hx : x ∈ Ico 1 p) :
    invP p x ∈ Ico 1 p ∧ x * invP p x ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hx1,hx2⟩ := mem_Ico.mp hx
  have hn : (x : ZMod p) ≠ 0 := by
    intro he
    have hu := ZMod.val_natCast_of_lt hx2
    rw [he, ZMod.val_zero] at hu
    omega
  have h : x * invP p x ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one, invP, ZMod.natCast_zmod_val]
    exact mul_inv_cancel₀ hn
  refine ⟨mem_Ico.mpr ⟨?_, ZMod.val_lt _⟩, h⟩
  by_contra! he
  have : invP p x = 0 := by omega
  rw [this,mul_zero] at h
  exact hp.ne_one (Nat.eq_one_of_dvd_one (Nat.modEq_zero_iff_dvd.mp h.symm))

open scoped Classical in
def atSet (p : ℕ) : Finset ℕ :=
  (Ico 1 p).filter (fun x => ∃ q : ℕ, q.Prime ∧
    12 * Real.sqrt p < (q:ℝ) ∧ q ∣ x ∧ q ∣ invP p x)

theorem at_small {p x q : ℕ} (hp : p.Prime) (hx : x ∈ Ico 1 p)
    (hq : 12 * Real.sqrt p < (q:ℝ)) (hd : q ∣ x) :
    x / q ∈ Icc 1 ⌊Real.sqrt p / 12⌋₊ := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  have h1 := Nat.mul_div_cancel' hd
  apply mem_Icc.mpr
  constructor
  · by_contra! he
    rw [Nat.lt_one_iff.mp he,mul_zero] at h1
    omega
  · apply Nat.le_floor
    have hr : 0 < Real.sqrt p := Real.sqrt_pos.2 (by exact_mod_cast hp.pos)
    have hb : (q : ℝ) * ↑(x / q) < p := by exact_mod_cast h1.trans_lt hu
    have hm := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq.le
      (Nat.cast_nonneg (α := ℝ) (x/q))) hb
    apply (le_of_mul_le_mul_left _ hr)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)]

theorem at_count {p : ℕ} (hp : p.Prime) (h : 1212153856 ≤ p) :
    (atSet p).card ≤ ⌊Real.sqrt p / 12⌋₊ ^ 2 := by
  classical
  have h2 : 2 < p := by omega
  have h3 : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
  let A := atSet p
  have hex : ∀ x ∈ A, ∃ q : ℕ, q < p ∧ Odd q ∧
      12 * Real.sqrt p < (q:ℝ) ∧ q ∣ x ∧ q ∣ invP p x := by
    intro x hx
    obtain ⟨hx',q,hq,hl,hxq,hyq⟩ := mem_filter.mp hx
    have hu := (Nat.le_of_dvd (mem_Ico.mp hx').1 hxq).trans_lt (mem_Ico.mp hx').2
    have hne : q ≠ 2 := by
      intro he
      subst q
      norm_num at hl
      linarith
    exact ⟨q,hu,hq.odd_of_ne_two hne,hl,hxq,hyq⟩
  choose! q hq using hex
  let f (x : ℕ) := (x / q x, invP p x / q x)
  let C := Icc 1 ⌊Real.sqrt p / 12⌋₊
  suffices A.card ≤ (C ×ˢ C).card by simpa [C, pow_two, Nat.card_Icc] using this
  have inv (x : ℕ) (hx : x ∈ A) :
      (q x * (f x).1) * (q x * (f x).2) ≡ 1 [MOD p] := by
    obtain ⟨_,_,_,hl,hr⟩ := hq x hx
    dsimp [f]
    rw [Nat.mul_div_cancel' hl, Nat.mul_div_cancel' hr]
    exact (at_inv hp (mem_filter.mp hx).1).2
  apply card_le_card_of_injOn f
  · intro x hx
    obtain ⟨_,_,hq',hl,hr⟩ := hq x hx
    have hx' := (mem_filter.mp hx).1
    exact mem_product.mpr ⟨at_small hp hx' hq' hl,at_small hp (at_inv hp hx').1 hq' hr⟩
  · intro x hx y hy he
    have hx' := hq x hx
    have hy' := hq y hy
    have eq := inv x hx
    rw [he] at eq
    have e := Inverse359505.cofactorUniq hp h2 hx'.1 hy'.1 hx'.2.1 hy'.2.1 eq (inv y hy)
    calc
      x = q x * (f x).1 := (Nat.mul_div_cancel' hx'.2.2.2.1).symm
      _ = q y * (f y).1 := by rw [he, e]
      _ = y := Nat.mul_div_cancel' hy'.2.2.2.1

open scoped Classical in
theorem at_large {p : ℕ} (hp : p.Prime) (h : 1212153856 ≤ p) :
    (((Ico 1 p).filter (fun x => ∃ q : ℕ, q.Prime ∧
       12 * Real.sqrt p < (q:ℝ) ∧ q ∣ x ∧ q ∣ invP p x)).card : ℝ) / p ≤ 1/144 := by
  change ((atSet p).card : ℝ) / p ≤ 1/144
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  apply (div_le_iff₀ pos).2
  have h1 : ((atSet p).card:ℝ) ≤ (⌊Real.sqrt p / 12⌋₊:ℝ)^2 := by
    exact_mod_cast at_count hp h
  have h2 := Nat.floor_le (show (0:ℝ) ≤ Real.sqrt p / 12 by positivity)
  exact h1.trans ((pow_le_pow_left₀ (by positivity) h2 2).trans (by
    rw [div_pow, Real.sq_sqrt pos.le]
    exact le_of_eq (by ring)))
end Brennan
end

end

/-! ## Smooth rectangle estimates conditional on the Kloosterman bound -/

section

/- Fourier estimates for the two sieve rectangles.
The estimates are conditional here on the Kloosterman bound AFK, to be
supplied at the end. We use two finite convolutions to bound each
trapezoidal weight, rounding both lengths down or both up. The upper
bound stays valid if the last term wraps around modulo the prime. -/

noncomputable section
open Finset AddChar
open scoped ComplexConjugate Real
namespace Brennan

def AFK (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ a b : ZMod p, a ≠ 0 ∨ b ≠ 0 →
    ‖∑ x : ZMod p, if x = 0 then (0:ℂ) else ZMod.stdAddChar (a*x+b*x⁻¹)‖ ≤ 2 * Real.sqrt p

namespace AF

variable {p : ℕ} [Fact p.Prime]

lemma orthog (b : ZMod p) :
    ∑ a : ZMod p, ZMod.stdAddChar (a * b) = if b = 0 then (p:ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split <;> simp

def coeff (I : Finset ℕ) (g : ℕ → ZMod p) (a : ZMod p) : ℂ :=
  ∑ i ∈ I, ZMod.stdAddChar (-(a * g i))

lemma coeff_zero (I : Finset ℕ) (g : ℕ → ZMod p) : coeff I g 0 = I.card := by
  simp [coeff, map_zero_eq_one]

lemma pair_char (x y : ZMod p) :
    ∑ a : ZMod p, ZMod.stdAddChar (-(a*x)) * conj (ZMod.stdAddChar (-(a*y))) =
      if y=x then (p:ℂ) else 0 := by
  have hpos : 0 < ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n]
    exact (Fact.out : p.Prime).pos
  calc
    _ = ∑ a : ZMod p, ZMod.stdAddChar (a * (y-x)) := by
      apply sum_congr rfl
      intro a _
      rw [AddChar.starComp_apply hpos, AddChar.inv_apply, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = _ := by simp only [orthog, sub_eq_zero]

lemma energy (I : Finset ℕ) (g : ℕ → ZMod p) (hg : Set.InjOn g I) :
    ∑ a : ZMod p, ‖coeff I g a‖ ^ 2 = (p : ℝ) * I.card := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', coeff, map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ I, (p:ℂ) := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      simp_rw [pair_char]
      refine sum_eq_single_of_mem i hi ?_ |>.trans ?_
      · intro j hj hji
        exact if_neg (fun e => hji (hg hj hi e.symm))
      · exact if_pos rfl
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

structure Box (p : ℕ) where
  I : Finset ℕ
  J : Finset ℕ
  g : ℕ → ZMod p
  h : ℕ → ZMod p
  ig : Set.InjOn g I
  ih : Set.InjOn h J

def Box.mass (G : Box p) : ℝ := (G.I.card:ℝ) * G.J.card
def Box.f (G : Box p) (x : ZMod p) : ℝ :=
  ∑ i ∈ G.I, ∑ j ∈ G.J, if x = G.g i + G.h j then (1:ℝ) else 0
def Box.c (G : Box p) (a : ZMod p) : ℂ :=
  coeff G.I G.g a * coeff G.J G.h a

lemma Box.f_nonneg (G : Box p) (x : ZMod p) : 0 ≤ G.f x := by
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split <;> norm_num))

omit [Fact p.Prime] in
lemma Box.mass_nonneg (G : Box p) : 0 ≤ G.mass := by
  unfold mass
  positivity

lemma Box.cz (G : Box p) : G.c 0 = (G.mass:ℂ) := by
  simp [c, coeff_zero, mass]

lemma Box.c_norm (G : Box p) : ∑ a : ZMod p, ‖G.c a‖ ≤ (p:ℝ) * √G.mass := by
  unfold c
  simp_rw [norm_mul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _
    (fun a => ‖coeff G.I G.g a‖) (fun a => ‖coeff G.J G.h a‖)).trans_eq ?_
  rw [energy G.I G.g G.ig, energy G.J G.h G.ih, ← Real.sqrt_mul (by positivity)]
  change √((p:ℝ) * G.I.card * (p * G.J.card)) = p * √((G.I.card:ℝ) * G.J.card)
  rw [show (p:ℝ) * G.I.card * (p * G.J.card) = (p:ℝ)^2 * ((G.I.card:ℝ) * G.J.card) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

lemma Box.expand (G : Box p) (x : ZMod p) :
    (p:ℂ) * G.f x = ∑ a : ZMod p, G.c a * ZMod.stdAddChar (a*x) := by
  simp only [f, Complex.ofReal_sum, apply_ite, Complex.ofReal_one,
    Complex.ofReal_zero, c, coeff, mul_sum, sum_mul]
  rw [sum_comm (s := G.I)]
  rw [sum_comm (s := (univ : Finset (ZMod p)))]
  apply sum_congr rfl
  intro j _
  rw [sum_comm (s := (univ : Finset (ZMod p)))]
  apply sum_congr rfl
  intro i _
  symm
  calc
    _ = ∑ a : ZMod p, ZMod.stdAddChar (a * (x - (G.g i + G.h j))) := by
      apply sum_congr rfl
      intro a _
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = _ := by simp only [orthog, sub_eq_zero, mul_one, mul_zero]

def kop (a b : ZMod p) : ℂ :=
  ∑ x : ZMod p, if x = 0 then (0:ℂ) else ZMod.stdAddChar (a*x+b*x⁻¹)

lemma kop_zero :
    kop (0 : ZMod p) 0 = (p:ℂ) - 1 := by
  have h (x : ZMod p) : (if x = 0 then (0:ℂ) else ZMod.stdAddChar (0*x+0*x⁻¹)) =
      1 - if x = 0 then 1 else 0 := by
    by_cases hx : x = 0 <;> simp [hx, map_zero_eq_one]
  unfold kop
  simp_rw [h]
  rw [sum_sub_distrib]
  simp [ZMod.card]

def dual (G H : Box p) (a b : ZMod p) : ℂ := G.c a * H.c b * kop a b

lemma prod_expand (G H : Box p) (x : ZMod p) :
    (p:ℂ)^2 * (if x=0 then (0:ℂ) else ↑(G.f x * H.f x⁻¹)) =
      ∑ a : ZMod p, ∑ b : ZMod p, G.c a * H.c b *
        (if x = 0 then (0:ℂ) else ZMod.stdAddChar (a*x+b*x⁻¹)) := by
  by_cases hx : x = 0
  · simp [hx]
  simp only [hx, if_false, Complex.ofReal_mul, pow_two]
  rw [mul_mul_mul_comm, G.expand, H.expand, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [map_add_eq_mul, mul_mul_mul_comm]

def massPair (G H : Box p) : ℝ :=
  ∑ x : ZMod p, if x=0 then 0 else G.f x * H.f x⁻¹

lemma pair_expand (G H : Box p) :
    (p:ℂ)^2 * (massPair G H : ℂ) = ∑ a : ZMod p, ∑ b : ZMod p, dual G H a b := by
  unfold massPair
  rw [Complex.ofReal_sum, mul_sum]
  simp_rw [apply_ite Complex.ofReal, Complex.ofReal_zero, prod_expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [dual, kop, mul_sum]

lemma term_error (K : AFK p) (G H : Box p) (a b : ZMod p) :
    ‖dual G H a b - (if a=0 then if b=0 then dual G H 0 0 else 0 else 0)‖ ≤
    ‖G.c a‖ * (‖H.c b‖ * (2 * √(p:ℝ))) := by
  by_cases h : a = 0 ∧ b = 0
  · rw [h.1, h.2, if_pos rfl, if_pos rfl, sub_self, norm_zero]
    positivity
  have hn : a ≠ 0 ∨ b ≠ 0 := not_and_or.mp h
  have hz : (if a=0 then if b=0 then dual G H 0 0 else 0 else 0) = 0 := by
    rcases hn with hn|hn <;> simp [hn]
  rw [hz, sub_zero, dual, norm_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (K a b (not_and_or.mp h)) (by positivity)

lemma error (K : AFK p) (G H : Box p) :
    |(p:ℝ)^2 * massPair G H - G.mass*H.mass*(p-1)| ≤
      (p:ℝ)^2 * (2 * √(p:ℝ) * √G.mass * √H.mass) := by
  have hz : (∑ a : ZMod p, ∑ b : ZMod p,
      if a=0 then if b=0 then dual G H 0 0 else 0 else 0) = dual G H 0 0 := by
    simp
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rw [pair_expand, ← kop_zero (p:=p), ← G.cz, ← H.cz]
  change ‖(∑ a : ZMod p, ∑ b : ZMod p, dual G H a b) - dual G H 0 0‖ ≤ _
  rw [← hz, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a : ZMod p, ∑ b : ZMod p, ‖G.c a‖ * (‖H.c b‖ * (2 * √(p:ℝ))) := by
      refine sum_le_sum (fun a _ => (norm_sum_le _ _).trans ?_)
      exact sum_le_sum (fun b _ => term_error K G H a b)
    _ ≤ _ := by
      simp_rw [← mul_sum, ← sum_mul]
      calc
        _ ≤ ((p:ℝ) * √G.mass) * ((p:ℝ) * √H.mass * (2 * √(p:ℝ))) := by
          gcongr
          · exact G.c_norm
          · exact H.c_norm
        _ = _ := by ring

lemma pairNat (G H : Box p) :
    massPair G H =
    ∑ x ∈ Ico 1 p, G.f (x:ZMod p) * H.f (x:ZMod p)⁻¹ := by
  have hx (a : ZMod p) : (if a=0 then 0 else G.f a * H.f a⁻¹) =
      if a ≠ 0 then G.f a * H.f a⁻¹ else 0 := by by_cases h : a=0 <;> simp [h]
  simp only [massPair, hx, ← sum_filter]
  refine sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and, ne_eq] at ha
    have hn : a.val ≠ 0 := by
      intro h
      apply ha
      apply ZMod.val_injective p
      simpa using h
    exact mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn, a.val_lt⟩
  · intro a _ b _ e
    exact ZMod.val_injective p e
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_Ico.mp hn
    refine ⟨(n:ZMod p), ?_, ZMod.val_natCast_of_lt h2⟩
    simp only [mem_filter, mem_univ, true_and, ne_eq]
    intro h
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt h2, ZMod.val_zero] at he
    omega
  · intro a _
    rw [ZMod.natCast_zmod_val]

def smooth (G H : Box p) (u v : ℝ) : ℝ :=
  (∑ x ∈ Ico 1 p, (u * G.f (x:ZMod p)) * (v * H.f (x:ZMod p)⁻¹)) / p

lemma smooth_eq (G H : Box p) (u v : ℝ) :
    smooth G H u v = u * v * massPair G H / p := by
  rw [smooth, pairNat, mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => mul_mul_mul_comm _ _ _ _)

lemma smoothBound (K : AFK p) (G H : Box p) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |smooth G H u v - (((p:ℝ)-1)/p) * (u*G.mass/p) * (v*H.mass/p)| ≤
      2 / √(p:ℝ) * (u*√G.mass) * (v*√H.mass) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsq : 0 < √(p:ℝ) := by positivity
  have h := mul_le_mul_of_nonneg_left (error K G H)
    (by positivity : (0:ℝ) ≤ u*v/(p:ℝ)^3)
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ u*v/(p:ℝ)^3), ← abs_mul] at h
  rw [smooth_eq]
  calc
    _ = |u*v/(p:ℝ)^3 * ((p:ℝ)^2*massPair G H - G.mass * H.mass * (p-1))| := by
      congr 1
      field_simp
    _ ≤ |u*v/(p:ℝ)^3| * ((p:ℝ)^2 * (2 * √(p:ℝ) * √G.mass * √H.mass)) := h
    _ = _ := by
      rw [abs_of_nonneg (by positivity)]
      field_simp
      rw [Real.sq_sqrt hp.le]

end AF
end Brennan
end

noncomputable section
open Finset
open scoped Real

namespace Brennan.AF

variable {p : ℕ} [Fact p.Prime]

lemma mulI (I : Finset ℕ) (hi : ∀ i ∈ I, i < p) {a : ZMod p} (ha : a ≠ 0) :
    Set.InjOn (fun i : ℕ => a * i) I := by
  intro i h₁ j h₂ h
  have hx : (i:ZMod p) = j := mul_left_cancel₀ ha h
  simpa only [ZMod.val_natCast_of_lt (hi i h₁), ZMod.val_natCast_of_lt (hi j h₂)] using
    congrArg ZMod.val hx

def grid (A B : ℕ) (hA : A < p) (hB : B < p) {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) : Box p where
  I := Icc 1 A
  J := range B
  g := fun i => a * i
  h := fun i => b * i
  ig := mulI _ (fun _ hi => lt_of_le_of_lt (mem_Icc.mp hi).2 hA) ha
  ih := mulI _ (fun _ hi => lt_trans (mem_range.mp hi) hB) hb

lemma grid_mass {A B : ℕ} (hA : A < p) (hB : B < p) {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (grid A B hA hB ha hb).mass = (A:ℝ)*B := by
  simp [Box.mass, grid, Nat.card_Icc]

lemma cast_pos {q : ℕ} (h : 1 ≤ q) (h' : q < p) : (q:ZMod p) ≠ 0 := by
  intro e
  have := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt h', ZMod.val_zero] at this
  exact (Nat.ne_of_gt h) this

end Brennan.AF
end

noncomputable section
open Finset
open scoped Real
namespace Brennan
namespace AF
variable {p : ℕ} [Fact p.Prime]

lemma minus_grid_ge {q N L : ℕ}
    (hA : N+L-1 < p) (hL : L < p) (hL0 : 0 < L) (hq : (q:ZMod p) ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ N) :
    (L:ℝ) ≤ (grid (N+L-1) L hA hL hq (neg_ne_zero.mpr hq)).f (q * n : ZMod p) := by
  change (L:ℝ) ≤ ∑ i ∈ Icc 1 (N+L-1), ∑ j ∈ range L,
      if (q * n : ZMod p) = q * i + -(q:ZMod p) * j then (1:ℝ) else 0
  rw [sum_comm]
  calc
    _ = ∑ _j ∈ range L, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      have hjs := mem_range.mp hj
      have hi : n+j ∈ Icc 1 (N+L-1) := mem_Icc.mpr ⟨by omega, by omega⟩
      refine le_trans ?_ (single_le_sum (fun _ _ => ?_) hi)
      · rw [if_pos (by push_cast; ring)]
      · split <;> norm_num

lemma shared_le_grid {q N L : ℕ}
    (hN : N = (p-1)/q) (hA : N+L-1 < p) (hL : L < p) (hL0 : 0 < L)
    (hq : (q:ZMod p) ≠ 0) :
    let G := grid (N+L-1) L hA hL hq (neg_ne_zero.mpr hq)
    (shared p q:ℝ)/p ≤ smooth G G (L:ℝ)⁻¹ (L:ℝ)⁻¹ := by
  let G := grid (N+L-1) L hA hL hq (neg_ne_zero.mpr hq)
  have cover : ∀ k : ℕ, 1 ≤ k → k < p → q ∣ k →
      1 ≤ (L:ℝ)⁻¹ * G.f (k:ZMod p) := by
    intro k hk hk' hqk
    have ho : 1 ≤ k / q := Nat.one_le_iff_ne_zero.mpr (by
      intro h
      have he := Nat.mul_div_cancel' hqk
      rw [h, mul_zero] at he
      omega)
    have hm : k / q ≤ N := hN.symm ▸ Nat.div_le_div_right (by omega : k ≤ p-1)
    have hg := minus_grid_ge hA hL hL0 hq ho hm
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hqk] at hg
    have hpL : (0:ℝ) < L := by exact_mod_cast hL0
    simpa only [inv_mul_cancel₀ hpL.ne'] using mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hpL.le)
  change (shared p q:ℝ)/p ≤ smooth G G (L:ℝ)⁻¹ (L:ℝ)⁻¹
  rw [shared, smooth, ← sum_boole]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x hx
  split
  · rename_i hxq
    have hnx : (x:ZMod p) ≠ 0 := cast_pos (mem_Ico.mp hx).1 (mem_Ico.mp hx).2
    have hi : 1 ≤ invP p x := Nat.one_le_iff_ne_zero.mpr (by
      intro hi
      apply inv_ne_zero hnx
      apply ZMod.val_injective p
      rw [ZMod.val_zero]
      exact hi)
    have h2 := cover (invP p x) hi (ZMod.val_lt _) hxq.2
    rw [invP, ZMod.natCast_zmod_val] at h2
    exact one_le_mul_of_one_le_of_one_le (cover x (mem_Ico.mp hx).1 (mem_Ico.mp hx).2 hxq.1) h2
  · exact mul_nonneg (mul_nonneg (by positivity) (G.f_nonneg _))
      (mul_nonneg (by positivity) (G.f_nonneg _))

lemma smooth_self_bound (K : AFK p) (G : Box p) {u : ℝ} (hu : 0 ≤ u) :
    smooth G G u u ≤ (u * G.mass / p)^2 + 2 * (u^2 * G.mass) / √(p:ℝ) := by
  have h := (abs_le.mp (smoothBound K G G hu hu)).2
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha : ((p:ℝ)-1)/p ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg (u * G.mass / p))
  have he : 2 / √(p:ℝ) * (u*√G.mass) * (u*√G.mass) =
      2 * (u^2 * G.mass) / √(p:ℝ) := by
    calc
      _ = 2 * (u^2 * (√G.mass)^2) / √(p:ℝ) := by ring
      _ = _ := by rw [Real.sq_sqrt G.mass_nonneg]
  rw [he] at h
  linarith only [h,hb]

end AF

open AF in
theorem af_shared {p : ℕ} [Fact p.Prime] (K : AFK p)
    (q : ℕ) (hq : 53 ≤ q) (hq' : q < p)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 4) :
    (shared p q:ℝ) / p ≤ (1+δ)^2 / (q:ℝ)^2 + 2*(1+1/δ) / Real.sqrt p := by
  let N := (p-1)/q
  let L := ⌈δ * N⌉₊
  have hn : 0 < N := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by omega)
  have hqN : N*q ≤ p-1 := Nat.div_mul_le_self (p-1) q
  have h5N : 5*N < p := by
    have h := Nat.mul_le_mul_right N (show 5 ≤ q by omega)
    rw [Nat.mul_comm q N] at h
    omega
  have hL0 : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hL4 : L ≤ 4*N := Nat.ceil_le.mpr (by
    push_cast
    exact mul_le_mul_of_nonneg_right hδ' (by positivity))
  have hA : N+L-1 < p := by omega
  have hL : L < p := by omega
  have hq0 : (q:ZMod p) ≠ 0 := cast_pos (by omega) hq'
  let G := grid (N+L-1) L hA hL hq0 (neg_ne_zero.mpr hq0)
  have hG : G.mass = ((N:ℝ)+L-1)*L := by
    rw [show G.mass = ((N+L-1:ℕ):ℝ) * L from grid_mass hA hL hq0 (neg_ne_zero.mpr hq0)]
    rw [Nat.cast_sub (by omega : 1 ≤ N+L), Nat.cast_add, Nat.cast_one]
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hqp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hLp : (0:ℝ) < L := by exact_mod_cast hL0
  have hu : (L:ℝ) < δ*N+1 := Nat.ceil_lt_add_one (by positivity)
  have hv : δ*N ≤ (L:ℝ) := Nat.le_ceil _
  have hnq : (N:ℝ)*q ≤ p := by exact_mod_cast hqN.trans (Nat.sub_le _ _)
  have c₁ : (L:ℝ)⁻¹ * G.mass / p ≤ (1+δ)/q := by
    rw [div_le_div_iff₀ hp hqp, hG, mul_comm ((N:ℝ)+L-1), inv_mul_cancel_left₀ hLp.ne']
    calc
      _ ≤ ((1+δ)*N)*q := mul_le_mul_of_nonneg_right (by linarith) hqp.le
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnq (by positivity)
  have c₂ : ((L:ℝ)⁻¹)^2 * G.mass ≤ 1+1/δ := by
    rw [hG]
    field_simp
    nlinarith
  refine (shared_le_grid (N:=N) rfl hA hL hL0 hq0).trans ?_
  refine (smooth_self_bound K G (by positivity : (0:ℝ) ≤ (L:ℝ)⁻¹)).trans ?_
  rw [← div_pow]
  have hm := G.mass_nonneg
  gcongr

end Brennan
end

noncomputable section
open Finset
namespace Brennan.AF

def countNat (d A B x : ℕ) : ℝ :=
   ∑ i ∈ Icc 1 A, ∑ j ∈ range B, if x = d*(i+j) then (1:ℝ) else 0

lemma count_nonneg (d A B x : ℕ) : 0 ≤ countNat d A B x := by
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split <;> norm_num))

lemma count_zero {d A B x : ℕ} (h : ¬d ∣ x) : countNat d A B x = 0 := by
  unfold countNat
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  exact if_neg (fun e => h ⟨i+j,e⟩)

lemma count_eq {d A B n : ℕ} (hd : 0 < d) (hAB : A ≤ B) :
    countNat d A B (d*n) = ((min n (min A (A+B-n)) : ℕ) : ℝ) := by
  have ht (i : ℕ) : (∑ j ∈ range B, if d*n = d*(i+j) then (1:ℝ) else 0)
       = if i ≤ n ∧ n-i < B then 1 else 0 := by
    by_cases h : i ≤ n
    · have he (j : ℕ) : d*n = d*(i+j) ↔ n-i = j := by
        rw [Nat.mul_right_inj hd.ne']
        omega
      simp only [he, sum_ite_eq, mem_range, h, true_and]
    · have he (j : ℕ) : d*n ≠ d*(i+j) := by
        rw [Ne, Nat.mul_right_inj hd.ne']
        omega
      simp [he, h]
  have hs : ((Icc 1 A).filter (fun i => i ≤ n ∧ n-i < B)) = Icc (n-B+1) (min n A) := by
    ext i
    simp only [mem_filter, mem_Icc]
    omega
  unfold countNat
  simp_rw [ht]
  rw [sum_boole, hs, Nat.card_Icc]
  congr 1
  omega

variable {p : ℕ} [Fact p.Prime]

lemma count_le_pos_grid {d A B : ℕ}
    (hA : A < p) (hB : B < p) (hd : (d:ZMod p) ≠ 0) (x : ℕ) :
    countNat d A B x ≤ (grid A B hA hB hd hd).f x := by
  unfold countNat
  refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
  change (if x = d*(i+j) then (1:ℝ) else 0) ≤
      if (x:ZMod p) = d*i + d*j then (1:ℝ) else 0
  by_cases e : x = d*(i+j)
  · rw [if_pos e, if_pos (by rw [e]; push_cast; ring)]
  · rw [if_neg e]
    split <;> norm_num

lemma pos_grid_eq_count {d A B : ℕ}
    (hA : A < p) (hB : B < p) (hd : (d:ZMod p) ≠ 0)
    (hd0 : 0 < d) (ht : d * (A+B) ≤ p) {x : ℕ} (hx : x < p) :
    (grid A B hA hB hd hd).f x = countNat d A B x := by
  symm
  unfold countNat
  refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
  change (if x = d*(i+j) then (1:ℝ) else 0) =
      if (x:ZMod p) = d*i + d*j then (1:ℝ) else 0
  have hn : d * (i+j) < p := by
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ?_ hd0) ht
    exact Nat.add_lt_add_of_le_of_lt (mem_Icc.mp hi).2 (mem_range.mp hj)
  have he : ((x:ZMod p) = d*i + d*j) ↔ x = d*(i+j) := by
    rw [← mul_add, ← Nat.cast_add, ← Nat.cast_mul]
    exact ⟨fun e => by simpa only [ZMod.val_natCast_of_lt hx,
      ZMod.val_natCast_of_lt hn] using congrArg ZMod.val e, fun e => congrArg _ e⟩
  simp only [he]

def scale (p d : ℕ) : ℝ := 10 * d / (p:ℝ)
def cut (p d x : ℕ) : ℝ := if d ∣ x then trap p x else 0

lemma scale_nonneg (p d : ℕ) : 0 ≤ scale p d := by unfold scale; positivity
lemma cut_nonneg (p d x : ℕ) : 0 ≤ cut p d x := by
  unfold cut trap
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma trap_scale {p d n : ℕ} :
    trap p (d*n) = max 0 (min (scale p d*n) (min 1 (10 - scale p d*n))) := by
  unfold trap scale
  rw [Nat.cast_mul, show 10 * ((d:ℝ)*n/p) = 10*d/p*n by ring]

lemma count_le_cut {p d A B : ℕ} (hd : 0 < d) (hAB : A ≤ B)
    (h₁ : scale p d * A ≤ 1) (h₂ : scale p d * B ≤ 9) (x : ℕ) :
    scale p d * countNat d A B x ≤ cut p d x := by
  unfold cut
  split
  · rename_i h
    rcases h with ⟨n,rfl⟩
    rw [count_eq hd hAB, trap_scale]
    have hc := scale_nonneg p d
    by_cases hn : n ≤ A+B
    · refine le_max_of_le_right (le_min ?_ (le_min ?_ ?_))
      · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) hc
      · refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hc) h₁
        exact (min_le_right _ _).trans (min_le_left _ _)
      · have hs : (scale p d) * ((A+B-n:ℕ):ℝ) ≤ 10 - scale p d*n := by
          rw [Nat.cast_sub hn, Nat.cast_add]
          linarith
        refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hc) hs
        exact (min_le_right _ _).trans (min_le_right _ _)
    · rw [Nat.sub_eq_zero_of_le (by omega : A+B ≤ n)]
      simp
  · rename_i h
    rw [count_zero h, mul_zero]

lemma cut_le_count {p d A B : ℕ} (hd : 0 < d) (hAB : A ≤ B)
    (h₁ : 1 ≤ scale p d * A) (h₂ : 9 ≤ scale p d * B) (x : ℕ) :
    cut p d x ≤ scale p d * countNat d A B x := by
  have hc := scale_nonneg p d
  have hz := mul_nonneg hc (count_nonneg d A B x)
  unfold cut
  split
  · rename_i h
    refine max_le hz ?_
    rcases h with ⟨n,rfl⟩
    rw [count_eq hd hAB, Nat.cast_min, Nat.cast_min, mul_min_of_nonneg _ _ hc,
        mul_min_of_nonneg _ _ hc]
    have he : 10 * (((d*n:ℕ):ℝ)/p) = scale p d * n := by
      unfold scale
      rw [Nat.cast_mul]
      ring
    rw [he]
    refine min_le_min le_rfl (min_le_min h₁ ?_)
    have hs : (A:ℝ) + B - n ≤ ((A+B-n:ℕ):ℝ) := by
      rw [sub_le_iff_le_add, ← Nat.cast_add, ← Nat.cast_add]
      exact Nat.cast_le.mpr (by omega)
    exact le_trans (by linarith : 10 - scale p d*n ≤ scale p d*((A:ℝ)+B-n))
      (mul_le_mul_of_nonneg_left hs hc)
  · exact hz

end Brennan.AF
end

noncomputable section
open Finset
open scoped Real
namespace Brennan.AF

def Nice (p d : ℕ) (G : Box p) : Prop :=
  |scale p d * G.mass/p - 0.9/(d:ℝ)| ≤ 20/(p:ℝ) ∧
    scale p d * √G.mass ≤ 3.001

lemma nice_of_mass {p d : ℕ} {G : Box p}
    (hp : (0:ℝ)<p) (hd : (0:ℝ)<d) (hu : scale p d ≤ 0.00002)
    (hm : |(scale p d)^2 * G.mass - 9| ≤ 20*scale p d) (hz : 0 ≤ G.mass) :
    Nice p d G := by
  constructor
  · have he : scale p d * G.mass/p - 0.9/(d:ℝ) =
        (scale p d ^ 2 * G.mass - 9) / (10 * d) := by
      unfold scale
      field_simp
      ring
    rw [he, abs_div, abs_of_pos (by positivity : (0:ℝ)<10*d)]
    refine (div_le_div_of_nonneg_right hm (by positivity : (0:ℝ) ≤ 10*d)).trans_eq ?_
    unfold scale
    field_simp

  · have he : (scale p d * √G.mass)^2 ≤ (3.001:ℝ)^2 := by
      rw [mul_pow, Real.sq_sqrt hz]
      linarith only [(abs_le.mp hm).2,hu]
    exact le_of_sq_le_sq he (by norm_num)

lemma close_sizes {u X Y : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 0.00002)
    (hx₁ : 1-u ≤ u*X) (hx₂ : u*X ≤ 1+u)
    (hy₁ : 9-u ≤ u*Y) (hy₂ : u*Y ≤ 9+u) :
    |u^2*(X*Y) - 9| ≤ 20*u := by
  have hlo := mul_le_mul hx₁ hy₁ (by linarith) (by linarith)
  have hhi := mul_le_mul hx₂ hy₂ (by linarith) (by linarith)
  rw [abs_le]
  constructor
  · nlinarith only [hlo, hu, sq_nonneg u]
  · nlinarith only [hhi, hu, hu']

def rounded (hi : Bool) (u r : ℝ) : ℕ := if hi then ⌈r/u⌉₊ else ⌊r/u⌋₊

lemma rounded_bounds (hi : Bool) {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    let A := rounded hi u r
    r-u ≤ u*A ∧ u*A ≤ r+u ∧ (if hi then r ≤ u*A else u*A ≤ r) := by
  have h : 0 ≤ r/u := by positivity
  cases hi
  · have ht := (le_div_iff₀ hu).mp (Nat.floor_le h)
    have hs := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one (r/u))
    simp only [rounded, Bool.false_eq_true, if_false]
    constructor
    · linarith
    constructor <;> linarith
  · have ht := (div_le_iff₀ hu).mp (Nat.le_ceil (r/u))
    have hs := (lt_div_iff₀ hu).mp
      (show (⌈r/u⌉₊:ℝ)-1 < r/u by linarith [Nat.ceil_lt_add_one h])
    simp only [rounded, if_true]
    constructor
    · linarith
    constructor <;> linarith

variable {p : ℕ} [Fact p.Prime]
lemma approximate (hp : 1212153856 ≤ p) {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 2209) (hi : Bool) :
    ∃ G : Box p, Nice p d G ∧
      ∀ x : ℕ, x < p → if hi then cut p d x ≤ scale p d * G.f x
        else scale p d * G.f x ≤ cut p d x := by
  let u := scale p d
  let A := rounded hi u 1
  let B := rounded hi u 9
  have hp' : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp₂ : (1212153856:ℝ) ≤ p := by exact_mod_cast hp
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd₂ : (d:ℝ) ≤ 2209 := by exact_mod_cast hd'
  have hdp : (0:ℝ)<d := by linarith
  have hu : 0 < u := by unfold u scale; positivity
  have hsmall : u ≤ 0.00002 := by
    unfold u scale
    rw [div_le_iff₀ hp']
    linarith only [hd₂,hp₂]
  have hprod : u*p = 10*(d:ℝ) := div_mul_cancel₀ _ hp'.ne'
  obtain ⟨ha₁,ha₂,ha₃⟩ : (1:ℝ)-u ≤ u*A ∧ u*A ≤ 1+u ∧
      (if hi then (1:ℝ) ≤ u*A else u*A ≤ 1) := rounded_bounds hi hu (by norm_num)
  obtain ⟨hb₁,hb₂,hb₃⟩ : (9:ℝ)-u ≤ u*B ∧ u*B ≤ 9+u ∧
      (if hi then (9:ℝ) ≤ u*B else u*B ≤ 9) := rounded_bounds hi hu (by norm_num)
  have hAB : A ≤ B := by
    exact Nat.cast_le (α:=ℝ) |>.mp (le_of_mul_le_mul_left (by linarith only [ha₂,hb₁,hsmall]) hu)
  have hB : B < p := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    exact lt_of_mul_lt_mul_left (by linarith only [hb₂,hsmall,hprod,hd₁]) hu.le
  have hA := hAB.trans_lt hB
  have hc : (d:ZMod p) ≠ 0 := cast_pos hd (by omega)
  let G := grid A B hA hB hc hc
  refine ⟨G, nice_of_mass hp' hdp hsmall ?_ G.mass_nonneg, ?_⟩
  · rw [show G.mass = (A:ℝ)*B from grid_mass hA hB hc hc]
    exact close_sizes hu.le hsmall ha₁ ha₂ hb₁ hb₂
  · intro x hx
    split
    · rename_i h
      rw [if_pos h] at ha₃ hb₃
      exact (cut_le_count hd hAB ha₃ hb₃ x).trans
        (mul_le_mul_of_nonneg_left (count_le_pos_grid hA hB hc x) hu.le)
    · rename_i h
      rw [if_neg h] at ha₃ hb₃
      have hs : d * (A+B) ≤ p := by
        have hn : 10 * (d:ℝ) * ((A:ℝ)+B) ≤ 10 * p := by
          rw [← hprod]
          nlinarith only [mul_le_mul_of_nonneg_right (show u*A+u*B ≤ (10:ℝ) by linarith) hp'.le]
        have hl : (d:ℝ) * ((A:ℝ)+B) ≤ p := by linarith only [hn]
        exact_mod_cast hl
      rw [show G.f (x:ZMod p) = countNat d A B x from pos_grid_eq_count hA hB hc hd hs hx]
      exact count_le_cut hd hAB ha₃ hb₃ x

end Brennan.AF
end

noncomputable section

open Finset
open scoped Real

namespace Brennan

namespace AF

lemma center_error {p x y a b : ℝ} (hp : 1212153856 ≤ p)
    (ha : |a| ≤ 0.9) (hb : |b| ≤ 0.9) (hx : |x-a| ≤ 20/p) (hy : |y-b| ≤ 20/p) :
    |((p-1)/p)*x*y - a*b| ≤ 41/p := by
  have hp' : 0 < p := by linarith only [hp]
  have hv : 20/p ≤ 0.1 := by rw [div_le_iff₀ hp']; linarith only [hp]
  have h₁ : |x| ≤ 1 := by
    rw [abs_le]
    obtain ⟨l,r⟩ := abs_le.mp ha
    obtain ⟨l',r'⟩ := abs_le.mp hx
    constructor <;> linarith
  have h₂ : |y| ≤ 1 := by
    rw [abs_le]
    obtain ⟨l,r⟩ := abs_le.mp hb
    obtain ⟨l',r'⟩ := abs_le.mp hy
    constructor <;> linarith
  have he : ((p-1)/p)*x*y - a*b = ((x-a)*y + a*(y-b)) - (x*y/p) := by
    field_simp
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) (le_refl _)).trans ?_
  rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos hp']
  calc
    _ ≤ (20/p*1 + 1*(20/p)) + 1*1/p := by
      have ha' : |a| ≤ 1 := by linarith
      gcongr
    _ = _ := by ring

lemma collect_error {P : ℝ} (hP : 1212153856 ≤ P) :
    2/√P*3.001*3.001 + 41/P ≤ 18.1/√P := by
  have hp : 0 < P := by linarith
  have hsp : (34816:ℝ) ≤ √P := Real.le_sqrt_of_sq_le (by linarith only [hP])
  have hs : 0 < √P := by positivity
  have he : 41/P ≤ 0.002/√P := by
    rw [div_le_div_iff₀ hp hs]
    nlinarith only [Real.sq_sqrt hp.le, mul_le_mul_of_nonneg_right hsp hs.le]
  refine (add_le_add (le_refl _) he).trans ?_
  field_simp
  norm_num

variable {p : ℕ} [Fact p.Prime]

lemma nice_error (K : AFK p) (hp : 1212153856 ≤ p) {d e : ℕ}
    (hd : 1 ≤ d) (he : 1 ≤ e) {G H : Box p} (hg : Nice p d G) (hh : Nice p e H) :
    |smooth G H (scale p d) (scale p e) - 0.81 / ((d:ℝ)*e)| ≤
      18.1/√(p:ℝ) := by
  have hp' : (1212153856:ℝ) ≤ p := by exact_mod_cast hp
  have had : |0.9/(d:ℝ)| ≤ 0.9 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)]
    linarith only [show (1:ℝ) ≤ d by exact_mod_cast hd]
  have hae : |0.9/(e:ℝ)| ≤ 0.9 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by exact_mod_cast he : (0:ℝ)<e)]
    linarith only [show (1:ℝ) ≤ e by exact_mod_cast he]
  have hm := center_error hp' had hae hg.1 hh.1
  rw [show (0.9:ℝ)/d * (0.9/e) = 0.81 / ((d:ℝ)*e) by rw [div_mul_div_comm]; norm_num] at hm
  have hu := scale_nonneg p d
  have hv := scale_nonneg p e
  have hs := smoothBound K G H hu hv
  refine (abs_sub_le _ _ _).trans (le_trans (add_le_add hs hm) ?_)
  refine le_trans ?_ (collect_error hp')
  have hl := hg.2
  have hr := hh.2
  gcongr

lemma cut_rect (p d e : ℕ) : rect p d e =
    (∑ i ∈ Ico 1 p, cut p d i * cut p e (invP p i)) / p := by
  unfold rect cut
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  by_cases h : d ∣ i <;> by_cases j : e ∣ invP p i <;> simp [h,j]

lemma compare_rect (hp : 1212153856 ≤ p) {d e : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 2209)
    (he : 1 ≤ e) (he' : e ≤ 2209) (hi : Bool) :
    ∃ G H : Box p, Nice p d G ∧ Nice p e H ∧
      if hi then rect p d e ≤ smooth G H (scale p d) (scale p e)
      else smooth G H (scale p d) (scale p e) ≤ rect p d e := by
  obtain ⟨G,hg,hl⟩ := approximate hp hd hd' hi
  obtain ⟨H,hh,hr⟩ := approximate hp he he' hi
  have hr' (i : ℕ) : if hi then cut p e (invP p i) ≤ scale p e * H.f (i:ZMod p)⁻¹
      else scale p e * H.f (i:ZMod p)⁻¹ ≤ cut p e (invP p i) := by
    have he₁ := hr (invP p i) (ZMod.val_lt _)
    rwa [invP, ZMod.natCast_zmod_val] at he₁
  refine ⟨G,H,hg,hh,?_⟩
  rw [cut_rect, smooth]
  cases hi
  · simp only [Bool.false_eq_true, if_false] at hl hr' ⊢
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum (fun i hi => mul_le_mul (hl i (mem_Ico.mp hi).2) (hr' i)
      (mul_nonneg (scale_nonneg _ _) (H.f_nonneg _)) (cut_nonneg _ _ _))
  · simp only [if_true] at hl hr' ⊢
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum (fun i hi => mul_le_mul (hl i (mem_Ico.mp hi).2) (hr' i)
      (cut_nonneg _ _ _) (mul_nonneg (scale_nonneg _ _) (G.f_nonneg _)))
end AF

open AF in
theorem af_rect {p : ℕ} [Fact p.Prime] (K : AFK p) (hp : 1212153856 ≤ p)
    (d e : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 2209) (he : 1 ≤ e) (he' : e ≤ 2209) :
    |rect p d e - 0.81 / ((d:ℝ)*e)| ≤ 18.1 / Real.sqrt p := by
  rw [abs_le]
  constructor
  · obtain ⟨G,H,hg,hh,hlo⟩ := compare_rect hp hd hd' he he' false
    simp only [Bool.false_eq_true, if_false] at hlo
    exact (abs_le.mp (nice_error K hp hd he hg hh)).1.trans (sub_le_sub hlo (le_refl _))
  · obtain ⟨G,H,hg,hh,hhi⟩ := compare_rect hp hd hd' he he' true
    simp only [if_true] at hhi
    exact (sub_le_sub hhi (le_refl _)).trans (abs_le.mp (nice_error K hp hd he hg hh)).2

end Brennan
end

end

/-! ## Proof of the Kloosterman bound -/

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/proofs/mo-290747.lean#L8-L6730 (via LTS Wiki)
/-
Third-party material. The sections marked KloostermanWeil below (Weil's bound via Carlitz's
recurrence and Stepanov's method) are adapted from
LeanPool/lean-pool, directory LeanPool/KloostermanWeil, commit 6b508831f8e5ea6ded0883ba2b3198560d5b1335,
itself adapted from Charlie Dorsey's Weil Bounds Toolkit
(https://github.com/charliedorsey/weil-bounds-toolkit).
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). Released under the Apache 2.0 license.
Changes made here: the module system lines were removed, the files were joined into one, the
Chinese remainder part was dropped, and a few proofs were adapted to Lean 4.33.1 and the pinned Mathlib.
Only the sections needed for the Weil bound are used here.
-/

-- ===== KloostermanWeil: Carlitz.FormalAlgebra =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Formal generating-series algebra

Formal power-series and coefficient identities underlying the Carlitz (1969)
generating method. The particular identities are derived in Lean.
-/

namespace KloostermanWeil.Carlitz

open PowerSeries

/-- The formal series with positive-degree coefficients `K n / n` and constant term zero. -/
noncomputable def KSeries (K : ℕ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0 else K n / (n : ℂ)

/-- The quadratic formal series `1 + K1 * X + q * X²`. -/
noncomputable def quadraticL (K1 q : ℂ) : ℂ⟦X⟧ :=
  1 + C K1 * X + C q * X ^ 2

@[simp] theorem constantCoeff_quadraticL (K1 q : ℂ) :
    constantCoeff (quadraticL K1 q) = 1 := by
  simp [quadraticL]

theorem derivative_log_mul_one_add_X_C :
    d⁄dX ℂ (log ℂ) * (1 + X) = 1 := by
  rw [deriv_log]
  ext n
  rw [mul_add, mul_one, map_add]
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_mul_X, pow_succ]

theorem derivative_logOf_mul_self
    {f : ℂ⟦X⟧} (hf : constantCoeff f = 1) :
    d⁄dX ℂ (logOf f) * f = d⁄dX ℂ f := by
  have hg0 : constantCoeff (f - 1) = 0 := by
    simp [hf]
  have hg : HasSubst (f - 1) :=
    HasSubst.of_constantCoeff_zero' hg0
  rw [logOf_eq, derivative_subst hg]
  have hlog :=
    congrArg (fun s : ℂ⟦X⟧ => substAlgHom hg s)
      derivative_log_mul_one_add_X_C
  simp only [map_mul, map_add, map_one, substAlgHom_X] at hlog
  have hlog' :
      ((d⁄dX ℂ (log ℂ)).subst (f - 1)) * f = 1 := by
    simpa [← coe_substAlgHom hg] using hlog
  rw [Derivation.map_sub, derivative_one, sub_zero]
  calc
    ((d⁄dX ℂ (log ℂ)).subst (f - 1) * d⁄dX ℂ f) * f =
        d⁄dX ℂ f * (((d⁄dX ℂ (log ℂ)).subst (f - 1)) * f) := by
          ring
    _ = d⁄dX ℂ f := by rw [hlog', mul_one]

@[simp] theorem coeff_KSeries_succ (K : ℕ → ℂ) (n : ℕ) :
    coeff (n + 1) (KSeries K) = K (n + 1) / ((n + 1 : ℕ) : ℂ) := by
  simp [KSeries]

theorem coeff_derivative_KSeries (K : ℕ → ℂ) (n : ℕ) :
    coeff n (d⁄dX ℂ (KSeries K)) = K (n + 1) := by
  rw [coeff_derivative, coeff_KSeries_succ]
  have hcast : (((n + 1 : ℕ) : ℂ)) = (n : ℂ) + 1 := by
    norm_num
  rw [hcast]
  field_simp

theorem coeff_quadraticL_of_three_le
    (K1 q : ℂ) {n : ℕ} (hn : 3 ≤ n) :
    coeff n (quadraticL K1 q) = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hn2 : n ≠ 2 := by omega
  simp [quadraticL, coeff_X, coeff_X_pow, hn0, hn1, hn2]

theorem coeff_mul_quadraticL
    (D : ℂ⟦X⟧) (K1 q : ℂ) (r : ℕ) :
    coeff (r + 2) (D * quadraticL K1 q) =
      coeff (r + 2) D +
        K1 * coeff (r + 1) D +
        q * coeff r D := by
  have h1 :
      coeff (r + 2) (D * (C K1 * X)) =
        coeff (r + 1) D * K1 := by
    rw [← mul_assoc]
    rw [show (X : ℂ⟦X⟧) = X ^ 1 by simp]
    rw [show r + 2 = (r + 1) + 1 by omega]
    simp [coeff_mul_C]
  have h2 :
      coeff (r + 2) (D * (C q * X ^ 2)) =
        coeff r D * q := by
    rw [← mul_assoc]
    rw [coeff_mul_X_pow]
    simp [coeff_mul_C]
  rw [quadraticL, mul_add, mul_add, map_add, map_add]
  rw [h1, h2]
  simp
  ring

theorem recurrence_shifted_of_generating_identity
    (K : ℕ → ℂ) (q : ℂ)
    (hgen :
      KSeries K = logOf (quadraticL (K 1) q)) :
    ∀ r : ℕ,
      K (r + 3) + K 1 * K (r + 2) + q * K (r + 1) = 0 := by
  intro r
  have hder :
      d⁄dX ℂ (KSeries K) * quadraticL (K 1) q =
        d⁄dX ℂ (quadraticL (K 1) q) := by
    rw [hgen]
    exact derivative_logOf_mul_self
      (constantCoeff_quadraticL (K 1) q)
  have hc := congrArg (coeff (r + 2)) hder
  rw [coeff_mul_quadraticL] at hc
  rw [coeff_derivative_KSeries, coeff_derivative_KSeries,
    coeff_derivative_KSeries] at hc
  rw [coeff_derivative, coeff_quadraticL_of_three_le (K 1) q (by omega)] at hc
  simp at hc
  simpa [mul_comm, mul_left_comm, mul_assoc,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc

theorem recurrence_of_generating_identity
    (K : ℕ → ℂ) (q : ℂ)
    (hgen :
      KSeries K = logOf (quadraticL (K 1) q)) :
    ∀ n : ℕ, 1 ≤ n →
      K (n + 2) + K 1 * K (n + 1) + q * K n = 0 := by
  intro n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    recurrence_shifted_of_generating_identity K q hgen r

open PowerSeries

theorem coeff_one_mul_quadraticL
    (D : ℂ⟦X⟧) (K1 q : ℂ) :
    coeff 1 (D * quadraticL K1 q) =
      coeff 1 D + K1 * coeff 0 D := by
  have h1 :
      coeff 1 (D * (C K1 * X)) =
        coeff 0 D * K1 := by
    rw [← mul_assoc]
    rw [show (X : ℂ⟦X⟧) = X ^ 1 by simp]
    simp [coeff_mul_C]
  have h2 :
      coeff 1 (D * (C q * X ^ 2)) = 0 := by
    rw [← mul_assoc]
    rw [coeff_mul_X_pow']
    simp
  rw [quadraticL, mul_add, mul_add, map_add, map_add]
  rw [h1, h2]
  simp
  ring

theorem K_two_eq_of_generating_identity
    (K : ℕ → ℂ) (q : ℂ)
    (hgen :
      KSeries K = logOf (quadraticL (K 1) q)) :
    K 2 = 2 * q - K 1 ^ 2 := by
  have hder :
      d⁄dX ℂ (KSeries K) * quadraticL (K 1) q =
        d⁄dX ℂ (quadraticL (K 1) q) := by
    rw [hgen]
    exact derivative_logOf_mul_self
      (constantCoeff_quadraticL (K 1) q)
  have hc := congrArg (coeff 1) hder
  rw [coeff_one_mul_quadraticL] at hc
  rw [coeff_derivative_KSeries, coeff_derivative_KSeries] at hc
  rw [coeff_derivative] at hc
  have hq2 : coeff 2 (quadraticL (K 1) q) = q := by
    simp [quadraticL]
  rw [hq2] at hc
  norm_num at hc ⊢
  linear_combination hc

open Polynomial PowerSeries

/-- The quadratic polynomial whose two roots encode the extension-sum recurrence. -/
noncomputable def spectralPoly (K1 q : ℂ) : ℂ[X] :=
  Polynomial.X ^ 2 +
    (Polynomial.C K1 * Polynomial.X +
      Polynomial.C q)

theorem spectralPoly_degree (K1 q : ℂ) :
    (spectralPoly K1 q).degree = 2 := by
  unfold spectralPoly
  rw [degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow 2
  · apply (degree_add_le _ _).trans_lt
    apply max_lt
    · exact (degree_C_mul_X_le K1).trans_lt (by norm_num)
    · exact degree_C_le.trans_lt (by norm_num)

theorem exists_spectral_roots_of_generating_identity
    (K : ℕ → ℂ) (q : ℂ)
    (hgen :
      KSeries K = logOf (quadraticL (K 1) q)) :
    ∃ α β : ℂ,
      α + β = -K 1 ∧
      α * β = q ∧
      ∀ n : ℕ, 1 ≤ n →
        K n = -(α ^ n + β ^ n) := by
  have hdeg : 0 < (spectralPoly (K 1) q).degree := by
    rw [spectralPoly_degree]
    norm_num
  obtain ⟨α, hαroot⟩ := Complex.exists_root hdeg
  have hα' :
      α ^ 2 + (K 1 * α + q) = 0 := by
    simpa [spectralPoly, Polynomial.IsRoot] using hαroot
  have hα :
      α ^ 2 + K 1 * α + q = 0 := by
    linear_combination hα'
  let β : ℂ := -K 1 - α
  have hsum : α + β = -K 1 := by
    dsimp [β]
    ring
  have hprod : α * β = q := by
    dsimp [β]
    linear_combination -hα
  have hβ :
      β ^ 2 + K 1 * β + q = 0 := by
    dsimp [β]
    linear_combination hα
  have hK2 := K_two_eq_of_generating_identity K q hgen
  have hrec := recurrence_of_generating_identity K q hgen
  have hSrec :
      ∀ n : ℕ,
        (-(α ^ (n + 2) + β ^ (n + 2))) +
            K 1 * (-(α ^ (n + 1) + β ^ (n + 1))) +
            q * (-(α ^ n + β ^ n)) = 0 := by
    intro n
    rw [show n + 2 = n + 2 by rfl, show n + 1 = n + 1 by rfl]
    rw [pow_add, pow_add, pow_add, pow_add]
    norm_num
    linear_combination
      -(α ^ n) * hα - (β ^ n) * hβ
  have hshift :
      ∀ r : ℕ,
        K (r + 1) = -(α ^ (r + 1) + β ^ (r + 1)) := by
    intro r
    induction r using Nat.twoStepInduction with
    | zero =>
        simp [hsum]
    | one =>
        rw [hK2]
        have hsquare :
            α ^ 2 + β ^ 2 = (K 1) ^ 2 - 2 * q := by
          calc
            α ^ 2 + β ^ 2 =
                (α + β) ^ 2 - 2 * (α * β) := by ring
            _ = (K 1) ^ 2 - 2 * q := by rw [hsum, hprod]; ring
        rw [hsquare]
        ring
    | more n ih0 ih1 =>
        have hk :=
          hrec (n + 1) (by omega)
        have hs := hSrec (n + 1)
        rw [ih1, ih0] at hk
        linear_combination hk - hs
  refine ⟨α, β, hsum, hprod, ?_⟩
  intro n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hshift r

end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.DicksonFiniteAlgebra =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Finite-field and Dickson-polynomial algebra

The finite-field notation, elementary Kloosterman sums and Dickson-polynomial
identities used in the Carlitz recurrence. See Carlitz (1969) for the method.
-/

namespace KloostermanWeil.Dickson

open Polynomial

/-- The prime residue ring used as the base field when `p` is prime. -/
abbrev Fp (p : ℕ) := ZMod p
/-- Polynomials over the prime residue ring. -/
abbrev FpPoly (p : ℕ) := Polynomial (Fp p)

/-- Base-field one-parameter Kloosterman sum in the source-normalized sign convention. -/
noncomputable def baseKloosterman
    (p : ℕ) [Fact p.Prime] (t : Fp p) : ℂ :=
  ∑ x : Fp p,
    if x = 0 then 0 else
      ZMod.stdAddChar (x + t * x⁻¹)

/-- Carlitz's multiplicative polynomial weight, specialized to K(1,t).
It is only used on monic polynomials; the zero-constant case is extended by zero. -/
noncomputable def etaPoly
    (p : ℕ) [Fact p.Prime] (t : Fp p) (f : FpPoly p) : ℂ :=
  if f.coeff 0 = 0 then 0
  else ZMod.stdAddChar
    (-f.nextCoeff - t * (f.coeff 1 / f.coeff 0))

lemma etaPoly_one
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    etaPoly p t 1 = 1 := by
  have h0 : (1 : FpPoly p).coeff 0 = 1 := by
    rw [Polynomial.coeff_one]
    norm_num
  have h1 : (1 : FpPoly p).coeff 1 = 0 := by
    rw [Polynomial.coeff_one]
    norm_num
  have hn : (1 : FpPoly p).nextCoeff = 0 := by
    simp [Polynomial.nextCoeff]
  rw [etaPoly, if_neg (by simp [h0])]
  rw [hn, h1, h0]
  simp

lemma etaPoly_mul_of_monic
    (p : ℕ) [Fact p.Prime] (t : Fp p)
    {f g : FpPoly p} (hf : f.Monic) (hg : g.Monic) :
    etaPoly p t (f * g) = etaPoly p t f * etaPoly p t g := by
  by_cases hf0 : f.coeff 0 = 0
  · have hfg0 : (f * g).coeff 0 = 0 := by
      rw [mul_coeff_zero, hf0, zero_mul]
    simp [etaPoly, hf0, hfg0]
  · by_cases hg0 : g.coeff 0 = 0
    · have hfg0 : (f * g).coeff 0 = 0 := by
        rw [mul_coeff_zero, hg0, mul_zero]
      simp [etaPoly, hg0, hfg0]
    · have hfg0 : (f * g).coeff 0 ≠ 0 := by
        rw [mul_coeff_zero]
        exact mul_ne_zero hf0 hg0
      rw [etaPoly, if_neg hfg0,
        etaPoly, if_neg hf0,
        etaPoly, if_neg hg0]
      have harg :
          -(f * g).nextCoeff -
              t * ((f * g).coeff 1 / (f * g).coeff 0) =
            (-f.nextCoeff - t * (f.coeff 1 / f.coeff 0)) +
            (-g.nextCoeff - t * (g.coeff 1 / g.coeff 0)) := by
        rw [hf.nextCoeff_mul hg, mul_coeff_zero, mul_coeff_one]
        field_simp [hf0, hg0]
        ring
      rw [harg, AddChar.map_add_eq_mul]

/-- Canonical monic polynomial with prescribed lower coefficients. -/
noncomputable def monicFromCoeffs
    (p n : ℕ) [Fact p.Prime] (a : Fin n → Fp p) : FpPoly p :=
  X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

lemma monicFromCoeffs_monic
    (p n : ℕ) [Fact p.Prime] (a : Fin n → Fp p) :
    (monicFromCoeffs p n a).Monic := by
  unfold monicFromCoeffs
  apply (monic_X_pow n).add_of_left
  simpa [degree_X_pow] using
    (degree_sum_fin_lt (fun i : Fin n => a i))

/-- The degree-n coefficient sum in the Carlitz L-polynomial. -/
noncomputable def A
    (p : ℕ) [Fact p.Prime] (t : Fp p) (n : ℕ) : ℂ :=
  ∑ a : Fin n → Fp p, etaPoly p t (monicFromCoeffs p n a)

/-- Degree one coefficient is the base Kloosterman sum. -/
theorem A_one_eq_K
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    A p t 1 = baseKloosterman p t := by
  unfold A baseKloosterman monicFromCoeffs
  simp only [Fin.sum_univ_one]
  let e1 : (Fin 1 → Fp p) ≃ Fp p := Equiv.funUnique (Fin 1) (Fp p)
  let e : (Fin 1 → Fp p) ≃ Fp p := e1.trans (Equiv.neg (Fp p))
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  change etaPoly p t (X ^ 1 + C (a 0) * X ^ 0) =
    if e a = 0 then 0 else ZMod.stdAddChar (e a + t * (e a)⁻¹)
  simp only [pow_one, pow_zero, mul_one]
  change etaPoly p t (X + C (a 0)) =
    if -a 0 = 0 then 0 else ZMod.stdAddChar (-a 0 + t * (-a 0)⁻¹)
  by_cases ha : a 0 = 0
  · simp [etaPoly, ha]
  · have hna : -a 0 ≠ 0 := neg_ne_zero.mpr ha
    simp [etaPoly, ha, hna, Polynomial.nextCoeff]
    congr 2
    field_simp [ha]
    ring

end KloostermanWeil.Dickson

namespace KloostermanWeil.Dickson

open Polynomial

theorem A_zero_eq_one
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    A p t 0 = 1 := by
  unfold A monicFromCoeffs
  simp [etaPoly_one]

/-- The monic quadratic with linear coefficient `b` and constant coefficient `c`. -/
noncomputable def monicQuadratic
    {p : ℕ} [Fact p.Prime] (b c : Fp p) : FpPoly p :=
  X ^ 2 + C b * X + C c

lemma monicQuadratic_monic
    {p : ℕ} [Fact p.Prime] (b c : Fp p) :
    (monicQuadratic b c).Monic := by
  unfold monicQuadratic
  rw [add_assoc]
  apply (monic_X_pow 2).add_of_left
  apply (degree_add_le _ _).trans_lt
  apply max_lt
  · exact (degree_C_mul_X_le b).trans_lt (by norm_num)
  · exact degree_C_le.trans_lt (by norm_num)

lemma monicQuadratic_coeff_zero
    {p : ℕ} [Fact p.Prime] (b c : Fp p) :
    (monicQuadratic b c).coeff 0 = c := by
  simp [monicQuadratic]

lemma monicQuadratic_coeff_one
    {p : ℕ} [Fact p.Prime] (b c : Fp p) :
    (monicQuadratic b c).coeff 1 = b := by
  simp [monicQuadratic]

lemma monicQuadratic_nextCoeff
    {p : ℕ} [Fact p.Prime] (b c : Fp p) :
    (monicQuadratic b c).nextCoeff = b := by
  have hdegD : (monicQuadratic b c).degree = (2 : WithBot ℕ) := by
    unfold monicQuadratic
    rw [add_assoc, degree_add_eq_left_of_degree_lt]
    · exact degree_X_pow 2
    · apply (degree_add_le _ _).trans_lt
      apply max_lt
      · exact (degree_C_mul_X_le b).trans_lt (by norm_num)
      · exact degree_C_le.trans_lt (by norm_num)
  have hdeg : (monicQuadratic b c).natDegree = 2 :=
    natDegree_eq_of_degree_eq_some hdegD
  simp [Polynomial.nextCoeff, hdeg, monicQuadratic_coeff_one]

lemma etaPoly_monicQuadratic
    (p : ℕ) [Fact p.Prime] (t b c : Fp p) :
    etaPoly p t (monicQuadratic b c) =
      if c = 0 then 0
      else ZMod.stdAddChar (-(1 + t / c) * b) := by
  rw [etaPoly]
  rw [monicQuadratic_coeff_zero, monicQuadratic_coeff_one,
    monicQuadratic_nextCoeff]
  by_cases hc : c = 0
  · simp [hc]
  · simp [hc]
    congr 2
    field_simp [hc]
    ring

lemma sum_etaPoly_monicQuadratic
    (p : ℕ) [Fact p.Prime] {t c : Fp p} (ht : t ≠ 0) :
    (∑ b : Fp p, etaPoly p t (monicQuadratic b c)) =
      if c = -t then (p : ℂ) else 0 := by
  by_cases hc0 : c = 0
  · have hcnt : c ≠ -t := by
      intro h
      apply ht
      exact neg_eq_zero.mp (h.symm.trans hc0)
    rw [if_neg hcnt]
    simp [etaPoly_monicQuadratic, hc0]
  · rw [show (∑ b : Fp p, etaPoly p t (monicQuadratic b c)) =
      ∑ b : Fp p, ZMod.stdAddChar (-(1 + t / c) * b) by
        apply Fintype.sum_congr
        intro b
        rw [etaPoly_monicQuadratic]
        simp [hc0]]
    by_cases hct : c = -t
    · subst c
      have ht0 : (-t : Fp p) ≠ 0 := neg_ne_zero.mpr ht
      have hcoef : -(1 + t / (-t)) = (0 : Fp p) := by
        have hdiv : t / (-t) = (-1 : Fp p) := by
          field_simp [ht]
        rw [hdiv]
        ring
      simp [hcoef, ZMod.card]
    · have hcoef : -(1 + t / c) ≠ (0 : Fp p) := by
        intro hz
        have hz' : 1 + t / c = 0 := neg_eq_zero.mp hz
        have : c = -t := by
          field_simp [hc0] at hz'
          linear_combination hz'
        exact hct this
      have hnontriv :
          ZMod.stdAddChar.mulShift (-(1 + t / c)) ≠ 1 :=
        ZMod.isPrimitive_stdAddChar p hcoef
      have hsum :=
        AddChar.sum_eq_zero_of_ne_one
          (R := Fp p) (R' := ℂ) hnontriv
      rw [if_neg hct]
      simpa [AddChar.mulShift_apply] using hsum

end KloostermanWeil.Dickson

namespace KloostermanWeil.Dickson

/-- Identify a two-entry coefficient vector with an ordered pair. -/
noncomputable def finTwoCoeffEquiv
    (p : ℕ) :
    (Fin 2 → Fp p) ≃ (Fp p × Fp p) :=
  (Fin.consEquiv (fun _ : Fin 2 => Fp p)).symm |>.trans
    (Equiv.prodCongr (Equiv.refl (Fp p)) (Equiv.funUnique (Fin 1) (Fp p)))

lemma finTwoCoeffEquiv_apply
    (p : ℕ) (a : Fin 2 → Fp p) :
    finTwoCoeffEquiv p a = (a 0, a 1) := by
  rfl

lemma monicFromCoeffs_two
    (p : ℕ) [Fact p.Prime] (a : Fin 2 → Fp p) :
    monicFromCoeffs p 2 a = monicQuadratic (a 1) (a 0) := by
  unfold monicFromCoeffs monicQuadratic
  rw [Fin.sum_univ_two]
  norm_num
  ring

theorem A_two_eq_card
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    A p t 2 = (p : ℂ) := by
  unfold A
  let e := finTwoCoeffEquiv p
  calc
    (∑ a : Fin 2 → Fp p, etaPoly p t (monicFromCoeffs p 2 a)) =
        ∑ z : Fp p × Fp p, etaPoly p t (monicQuadratic z.2 z.1) := by
          apply Fintype.sum_equiv e
          intro a
          rw [monicFromCoeffs_two, finTwoCoeffEquiv_apply]
    _ = ∑ c : Fp p, ∑ b : Fp p, etaPoly p t (monicQuadratic b c) := by
          rw [Fintype.sum_prod_type]
    _ = ∑ c : Fp p, if c = -t then (p : ℂ) else 0 := by
          apply Fintype.sum_congr
          intro c
          exact sum_etaPoly_monicQuadratic p ht
    _ = (p : ℂ) := by
          simp

end KloostermanWeil.Dickson

namespace KloostermanWeil.Dickson

open Polynomial

lemma coeff_fintype_sum
    {R ι : Type*} [Semiring R] [Fintype ι]
    (f : ι → Polynomial R) (j : ℕ) :
    (∑ i : ι, f i).coeff j = ∑ i : ι, (f i).coeff j := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

lemma monicFromCoeffs_degree
    (p n : ℕ) [Fact p.Prime] (a : Fin n → Fp p) :
    (monicFromCoeffs p n a).degree = n := by
  unfold monicFromCoeffs
  rw [degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow n
  · rw [degree_X_pow]
    exact degree_sum_fin_lt a

lemma monicFromCoeffs_coeff_lt
    (p n j : ℕ) [Fact p.Prime] (hj : j < n)
    (a : Fin n → Fp p) :
    (monicFromCoeffs p n a).coeff j = a ⟨j, hj⟩ := by
  unfold monicFromCoeffs
  rw [coeff_add, coeff_X_pow]
  rw [if_neg (Nat.ne_of_lt hj)]
  rw [zero_add, coeff_fintype_sum]
  simp_rw [coeff_C_mul_X_pow]
  let idx : Fin n := ⟨j, hj⟩
  calc
    (∑ x : Fin n, if j = (x : ℕ) then a x else 0) =
        ∑ x : Fin n, if x = idx then a x else 0 := by
          apply Fintype.sum_congr
          intro x
          by_cases h : x = idx
          · subst x
            simp [idx]
          · have hv : j ≠ (x : ℕ) := by
              intro heq
              apply h
              apply Fin.ext
              exact heq.symm
            simp [h, hv]
    _ = a idx := Fintype.sum_ite_eq' idx a
    _ = a ⟨j, hj⟩ := rfl

/-- The index of the final lower coefficient of a positive-degree monic polynomial. -/
noncomputable def lastIndex (n : ℕ) (hn : 0 < n) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn (by norm_num)⟩

lemma monicFromCoeffs_nextCoeff
    (p n : ℕ) [Fact p.Prime] (hn : 0 < n)
    (a : Fin n → Fp p) :
    (monicFromCoeffs p n a).nextCoeff = a (lastIndex n hn) := by
  have hd : (monicFromCoeffs p n a).natDegree = n :=
    natDegree_eq_of_degree_eq_some (monicFromCoeffs_degree p n a)
  rw [Polynomial.nextCoeff, hd, if_neg hn.ne']
  exact monicFromCoeffs_coeff_lt p n (n - 1)
    (Nat.sub_lt hn (by norm_num)) a

end KloostermanWeil.Dickson

namespace KloostermanWeil.Dickson

/-- Translate the final lower coefficient by `u`, keeping the other coefficients fixed. -/
noncomputable def shiftLastEquiv
    (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (u : Fp p) :
    (Fin n → Fp p) ≃ (Fin n → Fp p) where
  toFun a i :=
    if i = lastIndex n hn then a i + u else a i
  invFun a i :=
    if i = lastIndex n hn then a i - u else a i
  left_inv a := by
    funext i
    by_cases hi : i = lastIndex n hn
    · simp [hi]
    · simp [hi]
  right_inv a := by
    funext i
    by_cases hi : i = lastIndex n hn
    · simp [hi]
    · simp [hi]

lemma shiftLastEquiv_at_last
    (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (u : Fp p)
    (a : Fin n → Fp p) :
    shiftLastEquiv p n hn u a (lastIndex n hn) =
      a (lastIndex n hn) + u := by
  simp [shiftLastEquiv]

lemma shiftLastEquiv_at_zero
    (p n : ℕ) [Fact p.Prime] (hn2 : 2 ≤ n) (u : Fp p)
    (a : Fin n → Fp p) :
    shiftLastEquiv p n (lt_of_lt_of_le (by norm_num) hn2) u a
        ⟨0, lt_of_lt_of_le (by norm_num) hn2⟩ =
      a ⟨0, lt_of_lt_of_le (by norm_num) hn2⟩ := by
  let hn : 0 < n := lt_of_lt_of_le (by norm_num) hn2
  have hne :
      (⟨0, hn⟩ : Fin n) ≠ lastIndex n hn := by
    intro h
    have hv := congrArg Fin.val h
    simp [lastIndex] at hv
    omega
  simp [shiftLastEquiv, hne]

lemma shiftLastEquiv_at_one
    (p n : ℕ) [Fact p.Prime] (hn3 : 3 ≤ n) (u : Fp p)
    (a : Fin n → Fp p) :
    shiftLastEquiv p n (lt_of_lt_of_le (by norm_num) hn3) u a
        ⟨1, lt_of_lt_of_le (by norm_num) hn3⟩ =
      a ⟨1, lt_of_lt_of_le (by norm_num) hn3⟩ := by
  let hn : 0 < n := lt_of_lt_of_le (by norm_num) hn3
  have hne :
      (⟨1, by omega⟩ : Fin n) ≠ lastIndex n hn := by
    intro h
    have hv := congrArg Fin.val h
    simp [lastIndex] at hv
    omega
  simp [shiftLastEquiv, hne]

lemma etaPoly_shiftLast
    (p n : ℕ) [Fact p.Prime] (hn3 : 3 ≤ n)
    (t u : Fp p) (a : Fin n → Fp p) :
    etaPoly p t
        (monicFromCoeffs p n
          (shiftLastEquiv p n (lt_of_lt_of_le (by norm_num) hn3) u a)) =
      ZMod.stdAddChar (-u) * etaPoly p t (monicFromCoeffs p n a) := by
  let hn : 0 < n := lt_of_lt_of_le (by norm_num) hn3
  let sh := shiftLastEquiv p n hn u a
  have h0lt : 0 < n := hn
  have h1lt : 1 < n := by omega
  have hsh0 : sh ⟨0, h0lt⟩ = a ⟨0, h0lt⟩ := by
    dsimp [sh]
    exact shiftLastEquiv_at_zero p n (by omega) u a
  have hsh1 : sh ⟨1, h1lt⟩ = a ⟨1, h1lt⟩ := by
    dsimp [sh]
    exact shiftLastEquiv_at_one p n hn3 u a
  have hshL :
      sh (lastIndex n hn) = a (lastIndex n hn) + u := by
    dsimp [sh]
    exact shiftLastEquiv_at_last p n hn u a
  have hc0 :
      (monicFromCoeffs p n sh).coeff 0 =
        (monicFromCoeffs p n a).coeff 0 := by
    rw [monicFromCoeffs_coeff_lt p n 0 h0lt,
      monicFromCoeffs_coeff_lt p n 0 h0lt, hsh0]
  have hc1 :
      (monicFromCoeffs p n sh).coeff 1 =
        (monicFromCoeffs p n a).coeff 1 := by
    rw [monicFromCoeffs_coeff_lt p n 1 h1lt,
      monicFromCoeffs_coeff_lt p n 1 h1lt, hsh1]
  have hnxt :
      (monicFromCoeffs p n sh).nextCoeff =
        (monicFromCoeffs p n a).nextCoeff + u := by
    rw [monicFromCoeffs_nextCoeff p n hn sh,
      monicFromCoeffs_nextCoeff p n hn a, hshL]
  change etaPoly p t (monicFromCoeffs p n sh) =
    ZMod.stdAddChar (-u) * etaPoly p t (monicFromCoeffs p n a)
  by_cases hzero : (monicFromCoeffs p n a).coeff 0 = 0
  · have hzero' : (monicFromCoeffs p n sh).coeff 0 = 0 := by
      rwa [hc0]
    simp [etaPoly, hzero, hzero']
  · have hzero' : (monicFromCoeffs p n sh).coeff 0 ≠ 0 := by
      rwa [hc0]
    rw [etaPoly, if_neg hzero', etaPoly, if_neg hzero]
    rw [hnxt, hc1, hc0]
    have harg :
        (-( (monicFromCoeffs p n a).nextCoeff + u) -
            t * ((monicFromCoeffs p n a).coeff 1 /
              (monicFromCoeffs p n a).coeff 0)) =
          -u +
            (-(monicFromCoeffs p n a).nextCoeff -
              t * ((monicFromCoeffs p n a).coeff 1 /
                (monicFromCoeffs p n a).coeff 0)) := by
      ring
    rw [harg, AddChar.map_add_eq_mul]

theorem A_eq_zero_of_three_le
    (p n : ℕ) [Fact p.Prime] (hn3 : 3 ≤ n) (t : Fp p) :
    A p t n = 0 := by
  let hn : 0 < n := lt_of_lt_of_le (by norm_num) hn3
  let e := shiftLastEquiv p n hn (1 : Fp p)
  let S : ℂ := A p t n
  have hperm :
      (∑ a : Fin n → Fp p,
        etaPoly p t (monicFromCoeffs p n (e a))) = S := by
    unfold S A
    exact Equiv.sum_comp e
      (fun a : Fin n → Fp p => etaPoly p t (monicFromCoeffs p n a))
  have hphase :
      S = ZMod.stdAddChar (-1 : Fp p) * S := by
    calc
      S = ∑ a : Fin n → Fp p,
          etaPoly p t (monicFromCoeffs p n (e a)) := hperm.symm
      _ = ∑ a : Fin n → Fp p,
          ZMod.stdAddChar (-1 : Fp p) *
            etaPoly p t (monicFromCoeffs p n a) := by
            apply Fintype.sum_congr
            intro a
            exact etaPoly_shiftLast p n hn3 t 1 a
      _ = ZMod.stdAddChar (-1 : Fp p) *
          (∑ a : Fin n → Fp p,
            etaPoly p t (monicFromCoeffs p n a)) := by
            rw [Finset.mul_sum]
      _ = ZMod.stdAddChar (-1 : Fp p) * S := rfl
  have hne : ZMod.stdAddChar (-1 : Fp p) ≠ 1 := by
    intro h
    have hz :
        (-1 : Fp p) = 0 :=
      ((ZMod.isPrimitive_stdAddChar p).zmod_char_eq_one_iff p (-1)).mp h
    simp at hz
  have hzero :
      (ZMod.stdAddChar (-1 : Fp p) - 1) * S = 0 := by
    calc
      (ZMod.stdAddChar (-1 : Fp p) - 1) * S =
          ZMod.stdAddChar (-1 : Fp p) * S - S := by ring
      _ = 0 := by rw [← hphase, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

end KloostermanWeil.Dickson

namespace KloostermanWeil.Dickson

open Polynomial

theorem dickson_one_eval_add_of_mul
    {R : Type*} [CommRing R] (x y a : R) (hxy : x * y = a) :
    ∀ n : ℕ, (Polynomial.dickson 1 a n).eval (x + y) = x ^ n + y ^ n
  | 0 => by norm_num [Polynomial.dickson_zero]
  | 1 => by simp [Polynomial.dickson_one]
  | n + 2 => by
      rw [Polynomial.dickson_add_two, eval_sub, eval_mul, eval_X]
      simp only [eval_mul, eval_C]
      rw [dickson_one_eval_add_of_mul x y a hxy (n + 1),
        dickson_one_eval_add_of_mul x y a hxy n]
      rw [← hxy]
      simp only [pow_succ]
      ring

end KloostermanWeil.Dickson

end

-- ===== KloostermanWeil: Carlitz.FactorData =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Monic factorization data

Encodes monic polynomial factorizations as finite data for Carlitz-type generating
identities (Carlitz 1969).
-/

namespace KloostermanWeil.Carlitz

open Polynomial
open UniqueFactorizationMonoid

/-- Polynomials over the prime residue ring. -/
abbrev FpPoly (p : ℕ) := Polynomial (ZMod p)

/-- Monic polynomials of the specified natural degree. -/
def MonicDeg (p n : ℕ) :=
  {f : FpPoly p // f.Monic ∧ f.natDegree = n}

/-- Multisets of monic irreducibles whose degrees sum to the specified total degree. -/
def FactorData (p n : ℕ) :=
  {s : Multiset (FpPoly p) //
    (∀ q ∈ s, Irreducible q ∧ q.Monic) ∧
    (s.map Polynomial.natDegree).sum = n}

/-- The normalized irreducible factor multiset of a monic polynomial. -/
noncomputable def factorDataOf
    (p n : ℕ) [Fact p.Prime] :
    MonicDeg p n → FactorData p n := by
  intro f
  let s := normalizedFactors f.1
  have hfac : ∀ q ∈ s, Irreducible q ∧ q.Monic := by
    intro q hq
    refine ⟨irreducible_of_normalized_factor q hq, ?_⟩
    have hnorm := normalize_normalized_factor q hq
    exact (normalize_eq_self_iff_monic
      (ne_zero_of_mem_normalizedFactors hq)).mp hnorm
  refine ⟨s, hfac, ?_⟩
  have hprod :
      s.prod = f.1 := by
    dsimp [s]
    rw [prod_normalizedFactors_eq f.2.1.ne_zero,
      f.2.1.normalize_eq_self]
  calc
    (s.map Polynomial.natDegree).sum =
        s.prod.natDegree := by
          symm
          exact natDegree_multiset_prod_of_monic s
            (fun q hq => (hfac q hq).2)
    _ = f.1.natDegree := by rw [hprod]
    _ = n := f.2.2

/-- Reconstruct a monic polynomial by multiplying its irreducible factor data. -/
noncomputable def monicDegOfFactorData
    (p n : ℕ) [Fact p.Prime] :
    FactorData p n → MonicDeg p n := by
  intro s
  have hmonic : ∀ q ∈ s.1, q.Monic :=
    fun q hq => (s.2.1 q hq).2
  refine ⟨s.1.prod, ?_, ?_⟩
  · simpa using
      (monic_multiset_prod_of_monic s.1 (fun q => q) hmonic)
  · rw [natDegree_multiset_prod_of_monic s.1 hmonic]
    exact s.2.2

theorem factorData_left_inv
    (p n : ℕ) [Fact p.Prime] (f : MonicDeg p n) :
    monicDegOfFactorData p n (factorDataOf p n f) = f := by
  apply Subtype.ext
  change (normalizedFactors f.1).prod = f.1
  rw [prod_normalizedFactors_eq f.2.1.ne_zero,
    f.2.1.normalize_eq_self]

theorem factorData_right_inv
    (p n : ℕ) [Fact p.Prime] (s : FactorData p n) :
    factorDataOf p n (monicDegOfFactorData p n s) = s := by
  apply Subtype.ext
  change normalizedFactors s.1.prod = s.1
  rw [normalizedFactors_prod_eq s.1 (fun q hq => (s.2.1 q hq).1)]
  calc
    s.1.map normalize = s.1.map id := by
      apply Multiset.map_congr rfl
      intro q hq
      exact (s.2.1 q hq).2.normalize_eq_self
    _ = s.1 := Multiset.map_id _

/-- Unique factorization as an equivalence between monic polynomials and factor data. -/
noncomputable def monicFactorEquiv
    (p n : ℕ) [Fact p.Prime] :
    MonicDeg p n ≃ FactorData p n where
  toFun := factorDataOf p n
  invFun := monicDegOfFactorData p n
  left_inv := factorData_left_inv p n
  right_inv := factorData_right_inv p n

end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.CoefficientEquivalence =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Coefficients of monic polynomials

Equivalences between coefficient vectors and monic polynomials used in the Carlitz
factorization. The coefficient algebra is proved here.
-/

namespace KloostermanWeil.Carlitz

open Polynomial
open KloostermanWeil.Dickson

/-- Adjoin a leading coefficient of one to a vector of lower coefficients. -/
noncomputable def coeffVectorToMonic
    (p n : ℕ) [Fact p.Prime] :
    (Fin n → ZMod p) → MonicDeg p n := by
  intro a
  refine ⟨monicFromCoeffs p n a, monicFromCoeffs_monic p n a, ?_⟩
  exact natDegree_eq_of_degree_eq_some
    (monicFromCoeffs_degree p n a)

/-- Extract the coefficients below the leading term of a monic polynomial. -/
noncomputable def monicToCoeffVector
    (p n : ℕ) :
    MonicDeg p n → (Fin n → ZMod p) :=
  fun f i => f.1.coeff i

theorem coeffVector_left_inv
    (p n : ℕ) [Fact p.Prime] (a : Fin n → ZMod p) :
    monicToCoeffVector p n (coeffVectorToMonic p n a) = a := by
  funext i
  exact monicFromCoeffs_coeff_lt p n i.1 i.2 a

theorem coeffVector_right_inv
    (p n : ℕ) [Fact p.Prime] (f : MonicDeg p n) :
    coeffVectorToMonic p n (monicToCoeffVector p n f) = f := by
  apply Subtype.ext
  let g := monicFromCoeffs p n (monicToCoeffVector p n f)
  have hgMonic : g.Monic := monicFromCoeffs_monic p n _
  have hgDeg : g.natDegree = n :=
    natDegree_eq_of_degree_eq_some
      (monicFromCoeffs_degree p n (monicToCoeffVector p n f))
  change g = f.1
  apply Polynomial.ext
  intro k
  by_cases hk : k < n
  · change g.coeff k = f.1.coeff k
    simpa [g, monicToCoeffVector] using
      (monicFromCoeffs_coeff_lt p n k hk (monicToCoeffVector p n f))
  · have hnk : n ≤ k := Nat.le_of_not_gt hk
    by_cases hEq : k = n
    · subst k
      have hfTop : f.1.coeff n = 1 := by
        calc
          f.1.coeff n = f.1.leadingCoeff := by
            rw [Polynomial.leadingCoeff, f.2.2]
          _ = 1 := f.2.1
      have hgTop : g.coeff n = 1 := by
        calc
          g.coeff n = g.leadingCoeff := by
            rw [Polynomial.leadingCoeff, hgDeg]
          _ = 1 := hgMonic
      exact hgTop.trans hfTop.symm
    · have hlt : n < k := lt_of_le_of_ne hnk (Ne.symm hEq)
      have hf0 : f.1.coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt (by simpa [f.2.2] using hlt)
      have hg0 : g.coeff k = 0 :=
        coeff_eq_zero_of_natDegree_lt (by simpa [hgDeg] using hlt)
      exact hg0.trans hf0.symm

/-- Monic degree-`n` polynomials parametrized by their `n` lower coefficients. -/
noncomputable def coeffVectorEquivMonicDeg
    (p n : ℕ) [Fact p.Prime] :
    (Fin n → ZMod p) ≃ MonicDeg p n where
  toFun := coeffVectorToMonic p n
  invFun := monicToCoeffVector p n
  left_inv := coeffVector_left_inv p n
  right_inv := coeffVector_right_inv p n

end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.FactorWeight =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Multiplicative polynomial weights

Relates multiplicative polynomial weights to factorization data in the Carlitz (1969)
extension-sum construction.
-/

namespace KloostermanWeil.Carlitz

open Polynomial
open KloostermanWeil.Dickson

theorem etaPoly_multiset_prod_of_monic
    (p : ℕ) [Fact p.Prime] (t : ZMod p)
    (s : Multiset (Polynomial (ZMod p)))
    (hs : ∀ f ∈ s, f.Monic) :
    etaPoly p t s.prod =
      (s.map (etaPoly p t)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
      simp [etaPoly_one]
  | @cons f s ih =>
      have hf : f.Monic := hs f (Multiset.mem_cons_self _ _)
      have hs' : ∀ g ∈ s, g.Monic :=
        fun g hg => hs g (Multiset.mem_cons_of_mem hg)
      have hprod : s.prod.Monic := by
        simpa using
          (monic_multiset_prod_of_monic s (fun g => g) hs')
      rw [Multiset.prod_cons, etaPoly_mul_of_monic p t hf hprod,
        Multiset.map_cons, Multiset.prod_cons, ih hs']

/-- The product of the additive-character weights of the irreducible factors. -/
noncomputable def factorWeight
    (p : ℕ) [Fact p.Prime] (t : ZMod p) {n : ℕ}
    (s : FactorData p n) : ℂ :=
  (s.1.map (etaPoly p t)).prod

theorem etaPoly_eq_factorWeight
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (f : MonicDeg p n) :
    etaPoly p t f.1 =
      factorWeight p t (factorDataOf p n f) := by
  let s := UniqueFactorizationMonoid.normalizedFactors f.1
  have hmonic : ∀ q ∈ s, q.Monic := by
    intro q hq
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor q hq
    exact (normalize_eq_self_iff_monic
      (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hq)).mp hnorm
  have hprod : s.prod = f.1 := by
    dsimp [s]
    rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq f.2.1.ne_zero,
      f.2.1.normalize_eq_self]
  unfold factorWeight
  have hval :
      (factorDataOf p n f).1 =
        UniqueFactorizationMonoid.normalizedFactors f.1 := by
    rfl
  rw [hval]
  change etaPoly p t f.1 =
    ((UniqueFactorizationMonoid.normalizedFactors f.1).map
      (etaPoly p t)).prod
  calc
    etaPoly p t f.1 = etaPoly p t s.prod := by
      exact congrArg (etaPoly p t) hprod.symm
    _ = (s.map (etaPoly p t)).prod :=
      etaPoly_multiset_prod_of_monic p t s hmonic
    _ = ((UniqueFactorizationMonoid.normalizedFactors f.1).map
          (etaPoly p t)).prod := by
      rfl

/-- Parametrize irreducible factor data by the lower coefficients of its product. -/
noncomputable def coeffFactorEquiv
    (p n : ℕ) [Fact p.Prime] :
    (Fin n → ZMod p) ≃ FactorData p n :=
  (coeffVectorEquivMonicDeg p n).trans (monicFactorEquiv p n)

theorem A_eq_factorData_sum
    (p : ℕ) [Fact p.Prime] (t : ZMod p) (n : ℕ) :
    A p t n =
      letI : Fintype (FactorData p n) :=
        Fintype.ofEquiv (Fin n → ZMod p) (coeffFactorEquiv p n)
      ∑ s : FactorData p n, factorWeight p t s := by
  classical
  let e := coeffFactorEquiv p n
  let : Fintype (FactorData p n) :=
    Fintype.ofEquiv (Fin n → ZMod p) e
  unfold A
  refine Fintype.sum_equiv e _ _ ?_
  intro a
  change etaPoly p t (monicFromCoeffs p n a) =
    factorWeight p t
      (factorDataOf p n (coeffVectorToMonic p n a))
  exact etaPoly_eq_factorWeight p n t
    (coeffVectorToMonic p n a)

end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Weil.PrimeFoundation =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Prime Kloosterman sums and normalization

Additive-character conventions and elementary identities for the classical prime sums.
References: Weil (1948); Harcos (2015), equation (1).
-/

namespace KloostermanWeil

/-- The prime-modulus sum of the additive phase `b*x + a/x` over nonzero residues. -/
noncomputable def kloostermanSumPrime (p : ℕ) [Fact p.Prime]
    (a b : ZMod p) : ℂ :=
  ∑ x : ZMod p, if x = 0 then 0 else ZMod.stdAddChar (b * x + a * x⁻¹)

/-- Inversion as an involutive permutation of a prime residue field, including zero. -/
noncomputable def zmodInvEquiv (p : ℕ) [Fact p.Prime] : ZMod p ≃ ZMod p where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv

lemma kloostermanSumPrime_zero_left (p : ℕ) [Fact p.Prime]
    (b : ZMod p) (hb : b ≠ 0) :
    kloostermanSumPrime p 0 b = -1 := by
  unfold kloostermanSumPrime
  rw [← gaussSum_one_left (ψ := (ZMod.stdAddChar (N := p)).mulShift b)]
  · rw [gaussSum]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h0 : x = 0
    · subst x
      simp [MulChar.map_zero]
    · have hxunit : IsUnit x := isUnit_iff_ne_zero.mpr h0
      simp [h0, AddChar.mulShift_apply, MulChar.one_apply hxunit]
  · intro h
    have hp : (ZMod.stdAddChar (N := p)).IsPrimitive :=
      ZMod.isPrimitive_stdAddChar p
    exact hp hb h

lemma kloostermanSumPrime_comm (p : ℕ) [Fact p.Prime]
    (a b : ZMod p) :
    kloostermanSumPrime p a b = kloostermanSumPrime p b a := by
  unfold kloostermanSumPrime
  apply Fintype.sum_equiv (zmodInvEquiv p)
  intro x
  by_cases h0 : x = 0
  · subst x
    simp [zmodInvEquiv]
  · have hinv0 : x⁻¹ ≠ 0 := inv_ne_zero h0
    simp [zmodInvEquiv, h0, hinv0, add_comm]

lemma kloostermanSumPrime_zero_right (p : ℕ) [Fact p.Prime]
    (a : ZMod p) (ha : a ≠ 0) :
    kloostermanSumPrime p a 0 = -1 := by
  rw [kloostermanSumPrime_comm]
  exact kloostermanSumPrime_zero_left p a ha

lemma kloostermanSumPrime_zero_zero (p : ℕ) [Fact p.Prime] :
    kloostermanSumPrime p 0 0 = (p : ℂ) - 1 := by
  unfold kloostermanSumPrime
  simp only [zero_mul, add_zero, AddChar.map_zero_eq_one]
  have hone :
      (∑ x : ZMod p, if x = 0 then (1 : ℂ) else 0) = 1 := by
    exact Fintype.sum_ite_eq' 0 (fun _ : ZMod p => (1 : ℂ))
  calc
    (∑ x : ZMod p, if x = 0 then 0 else (1 : ℂ)) =
        ∑ x : ZMod p, ((1 : ℂ) - if x = 0 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro x hx
          by_cases h0 : x = 0 <;> simp [h0]
    _ = (∑ _x : ZMod p, (1 : ℂ)) -
        (∑ x : ZMod p, if x = 0 then (1 : ℂ) else 0) := by
          rw [Finset.sum_sub_distrib]
    _ = (p : ℂ) - 1 := by
          rw [hone]
          simp

/-- The prime Kloosterman bound with both coefficients nonzero, proved by `prime_bound`. -/
def PrimeNondegenerateWeil : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : ZMod p),
    a ≠ 0 → b ≠ 0 →
      ‖kloostermanSumPrime p a b‖ ≤ 2 * Real.sqrt p

/-- Classical prime Kloosterman sum in conventional coefficient order:
    S(m,n;p) = ∑_{x mod p, x ≠ 0} e_p(m x + n x⁻¹).
This matches Weil (1948), up to the standard additive-character notation. -/
noncomputable def weilKloostermanPrime
    (p : ℕ) [Fact p.Prime] (m n : ZMod p) : ℂ :=
  ∑ x : ZMod p,
    if x = 0 then 0 else ZMod.stdAddChar (m * x + n * x⁻¹)

/-- Exact normalization bridge: the prime sum agrees with the classical
Kloosterman sum with the two coefficients named in the opposite order. -/
theorem kloostermanSumPrime_eq_weilKloostermanPrime
    (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    kloostermanSumPrime p a b = weilKloostermanPrime p b a := by
  rfl

/-- Classical prime Kloosterman–Weil bound in conventional coefficient order.
This proposition is proved in `LeanPool.KloostermanWeil.Weil.PrimeKloosterman` using a
Carlitz recurrence and a Stepanov point-count estimate.

Source: André Weil, 'On Some Exponential Sums',
Proc. Natl. Acad. Sci. U.S.A. 34 (1948), 204-207,
DOI 10.1073/pnas.34.5.204. -/
def Weil1948PrimeKloostermanBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m n : ZMod p),
    m ≠ 0 → n ≠ 0 →
      ‖weilKloostermanPrime p m n‖ ≤ 2 * Real.sqrt p

/-- The nondegenerate formulation and the classical Weil statement are exactly
equivalent; there is no remaining normalization or convention gap. -/
theorem primeNondegenerateWeil_iff_weil1948 :
    PrimeNondegenerateWeil ↔ Weil1948PrimeKloostermanBound := by
  constructor
  · intro h p _ m n hm hn
    rw [← kloostermanSumPrime_eq_weilKloostermanPrime p n m]
    exact h p n m hn hm
  · intro h p _ a b ha hb
    rw [kloostermanSumPrime_eq_weilKloostermanPrime]
    exact h p b a hb ha

/-- Elementary nonzero scaling reduction:
for nonzero m,n mod p, K_p(n,m) = K_p(m*n,1), equivalently in the
source-normalized order S(m,n;p) = S(1,m*n;p). -/
theorem weilKloostermanPrime_scaling
    (p : ℕ) [Fact p.Prime] (m n : ZMod p)
    (hm : m ≠ 0) :
    weilKloostermanPrime p m n =
      weilKloostermanPrime p 1 (m * n) := by
  unfold weilKloostermanPrime
  let e : ZMod p ≃ ZMod p :=
    Equiv.mulLeft₀ m hm
  apply Fintype.sum_equiv e
  intro x
  by_cases hx : x = 0
  · subst x
    simp [e, Equiv.mulLeft₀]
  · have hmx : m * x ≠ 0 := mul_ne_zero hm hx
    have hminv : m * m⁻¹ = (1 : ZMod p) := mul_inv_cancel₀ hm
    change
      (if x = 0 then 0 else ZMod.stdAddChar (m * x + n * x⁻¹)) =
      (if m * x = 0 then 0
       else ZMod.stdAddChar (1 * (m * x) + (m * n) * (m * x)⁻¹))
    rw [if_neg hx, if_neg hmx, one_mul, mul_inv_rev]
    congr 2
    calc
      n * x⁻¹ = (n * x⁻¹) * 1 := by rw [mul_one]
      _ = (n * x⁻¹) * (m * m⁻¹) := by rw [hminv]
      _ = m * n * (x⁻¹ * m⁻¹) := by ac_rfl

theorem kloostermanSumPrime_scaling
    (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (hb : b ≠ 0) :
    kloostermanSumPrime p a b =
      kloostermanSumPrime p (b * a) 1 := by
  rw [kloostermanSumPrime_eq_weilKloostermanPrime]
  rw [weilKloostermanPrime_scaling p b a hb]
  rfl

/-- The prime Kloosterman bound after normalizing the linear coefficient to one. -/
def OneParameterPrimeWeil : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a : ZMod p),
    a ≠ 0 →
      ‖kloostermanSumPrime p a 1‖ ≤ 2 * Real.sqrt p

theorem primeNondegenerateWeil_iff_oneParameter :
    PrimeNondegenerateWeil ↔ OneParameterPrimeWeil := by
  constructor
  · intro h p _ a ha
    exact h p a 1 ha one_ne_zero
  · intro h p _ a b ha hb
    rw [kloostermanSumPrime_scaling p a b hb]
    exact h p (b * a) (mul_ne_zero hb ha)

end KloostermanWeil

end

-- ===== KloostermanWeil: Carlitz.ExtensionDefinitions =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Extension-field Kloosterman sums

Defines additive characters, trace maps and sums over finite extensions. Compare
Carlitz (1969), equations (2.8)–(2.13); the exact Lean normalization is specified by
the definitions below.
-/

namespace KloostermanWeil.Carlitz

/-- The prime residue ring used as the base field when `p` is prime. -/
abbrev Fp (p : ℕ) := ZMod p
/-- The chosen finite Galois extension of the prime field. -/
abbrev Ext (p n : ℕ) [Fact p.Prime] := GaloisField p n

/-- Canonical additive character on the chosen degree-n extension:
the base standard additive character composed with algebra trace. -/
noncomputable def psiExt
    (p n : ℕ) [Fact p.Prime] :
    AddChar (Ext p n) ℂ where
  toFun x := ZMod.stdAddChar (Algebra.trace (Fp p) (Ext p n) x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [map_add, AddChar.map_add_eq_mul]

/-- Carlitz extension-field Kloosterman sum in prime-modulus argument/sign convention. -/
noncomputable def Kext
    (p n : ℕ) [Fact p.Prime] (t : Fp p) : ℂ := by
  classical
  letI := Fintype.ofFinite (Ext p n)
  exact ∑ x : Ext p n,
    if x = 0 then 0
    else psiExt p n
      (x + algebraMap (Fp p) (Ext p n) t * x⁻¹)

/-- Canonical degree-one change of variables from the base field. -/
noncomputable def degreeOneEquiv
    (p : ℕ) [Fact p.Prime] :
    Fp p ≃ₐ[Fp p] Ext p 1 :=
  (GaloisField.equivZmodP p).symm

lemma trace_degreeOneEquiv
    (p : ℕ) [Fact p.Prime] (x : Fp p) :
    Algebra.trace (Fp p) (Ext p 1) (degreeOneEquiv p x) = x := by
  rw [Algebra.trace_eq_of_algEquiv (degreeOneEquiv p) x]
  exact Algebra.trace_self_apply x

lemma psiExt_degreeOneEquiv
    (p : ℕ) [Fact p.Prime] (x : Fp p) :
    psiExt p 1 (degreeOneEquiv p x) = ZMod.stdAddChar x := by
  simp [psiExt, trace_degreeOneEquiv]

theorem Kext_one_eq_kloostermanSumPrime
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    Kext p 1 t = KloostermanWeil.kloostermanSumPrime p t 1 := by
  classical
  let := Fintype.ofFinite (Ext p 1)
  let e := degreeOneEquiv p
  unfold Kext KloostermanWeil.kloostermanSumPrime
  symm
  refine Fintype.sum_equiv e.toEquiv
    (fun x : Fp p =>
      if x = 0 then (0 : ℂ) else
        ZMod.stdAddChar (1 * x + t * x⁻¹))
    (fun y : Ext p 1 =>
      if y = 0 then (0 : ℂ) else
        psiExt p 1 (y + algebraMap (Fp p) (Ext p 1) t * y⁻¹)) ?_
  intro x
  by_cases hx : x = 0
  · subst hx
    simp [e, degreeOneEquiv]
  · have hex : e.toEquiv x ≠ 0 := by
      simpa using ((map_ne_zero e).2 hx)
    simp only [if_neg hx, if_neg hex]
    change ZMod.stdAddChar (1 * x + t * x⁻¹) =
      psiExt p 1
        (e x + algebraMap (Fp p) (Ext p 1) t * (e x)⁻¹)
    have het :
        e t = algebraMap (Fp p) (Ext p 1) t := by
      simpa using e.commutes t
    have harg :
        e (x + t * x⁻¹) =
          e x + algebraMap (Fp p) (Ext p 1) t * (e x)⁻¹ := by
      rw [map_add, map_mul, map_inv₀, het]
    rw [← harg, psiExt_degreeOneEquiv]
    simp

end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.MinimalPolynomialInverse =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Minimal polynomials and inverse sums

Minimal-polynomial identities used to express inverse terms in extension-field
Kloosterman sums (Carlitz 1969).
-/

namespace KloostermanWeil.Carlitz

open Polynomial

lemma minpoly_coeff_zero_ne_zero_of_ne_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (minpoly K x).coeff 0 ≠ 0 := by
  intro h0
  have hXd : (X : Polynomial K) ∣ minpoly K x :=
    Polynomial.X_dvd_iff.mpr h0
  have hminIrred : Irreducible (minpoly K x) :=
    minpoly.irreducible (IsIntegral.of_finite K x)
  have hrev : minpoly K x ∣ (X : Polynomial K) :=
    (irreducible_X : Irreducible (X : Polynomial K)).dvd_symm hminIrred hXd
  obtain ⟨g, hg⟩ := hrev
  have heval := congrArg (fun f : Polynomial K => Polynomial.aeval x f) hg
  simp only [map_mul, aeval_X, minpoly.aeval, zero_mul] at heval
  exact hx heval

lemma adjoin_inv_eq_adjoin
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} :
    IntermediateField.adjoin K ({x⁻¹} : Set L) =
      IntermediateField.adjoin K ({x} : Set L) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst y
    exact (IntermediateField.adjoin K ({x} : Set L)).inv_mem
      (IntermediateField.mem_adjoin_simple_self K x)
  · rw [IntermediateField.adjoin_le_iff]
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst y
    have hxin :
        x⁻¹ ∈ IntermediateField.adjoin K ({x⁻¹} : Set L) :=
      IntermediateField.mem_adjoin_simple_self K x⁻¹
    have hinv :=
      (IntermediateField.adjoin K ({x⁻¹} : Set L)).inv_mem hxin
    simpa only [inv_inv, SetLike.mem_coe] using hinv

lemma minpoly_inv_natDegree_eq
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} :
    (minpoly K x⁻¹).natDegree = (minpoly K x).natDegree := by
  have hxint : IsIntegral K x := IsIntegral.of_finite K x
  have hxinvint : IsIntegral K x⁻¹ := IsIntegral.of_finite K x⁻¹
  calc
    (minpoly K x⁻¹).natDegree =
        Module.finrank K
          (IntermediateField.adjoin K ({x⁻¹} : Set L)) := by
      symm
      exact IntermediateField.adjoin.finrank hxinvint
    _ =
        Module.finrank K
          (IntermediateField.adjoin K ({x} : Set L)) := by
      rw [adjoin_inv_eq_adjoin]
    _ = (minpoly K x).natDegree :=
      IntermediateField.adjoin.finrank hxint

/-- The reciprocal minimal polynomial normalized using its constant coefficient. -/
noncomputable def invMinpolyCandidate
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    (x : L) : Polynomial K :=
  C ((minpoly K x).coeff 0)⁻¹ * (minpoly K x).reverse

lemma invMinpolyCandidate_monic
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (invMinpolyCandidate K L x).Monic := by
  let P := minpoly K x
  have hc : P.coeff 0 ≠ 0 := by
    exact minpoly_coeff_zero_ne_zero_of_ne_zero hx
  have htrail : P.trailingCoeff = P.coeff 0 :=
    Polynomial.trailingCoeff_eq_coeff_zero hc
  unfold invMinpolyCandidate
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, Polynomial.reverse_leadingCoeff, htrail]
  exact inv_mul_cancel₀ hc

lemma invMinpolyCandidate_aeval_inv
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x : L} (hx : x ≠ 0) :
    Polynomial.aeval x⁻¹ (invMinpolyCandidate K L x) = 0 := by
  let : Invertible x := invertibleOfNonzero hx
  unfold invMinpolyCandidate
  rw [Polynomial.aeval_mul, Polynomial.aeval_C]
  apply mul_eq_zero_of_right
  change Polynomial.eval₂ (algebraMap K L) x⁻¹ (minpoly K x).reverse = 0
  have h :=
    (Polynomial.eval₂_reverse_eq_zero_iff
      (algebraMap K L) x (minpoly K x)).2
      (by simpa [Polynomial.aeval_def] using minpoly.aeval K x)
  simpa using h

lemma invMinpolyCandidate_natDegree
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (invMinpolyCandidate K L x).natDegree =
      (minpoly K x).natDegree := by
  let P := minpoly K x
  have hc : P.coeff 0 ≠ 0 :=
    minpoly_coeff_zero_ne_zero_of_ne_zero hx
  have hrevdeg : P.reverse.natDegree = P.natDegree := by
    rw [Polynomial.reverse_natDegree,
      (Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc))]
    omega
  unfold invMinpolyCandidate
  rw [Polynomial.natDegree_C_mul (inv_ne_zero hc)]
  exact hrevdeg

theorem minpoly_inv_eq_normalized_reverse
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    minpoly K x⁻¹ =
      invMinpolyCandidate K L x := by
  symm
  apply minpoly.unique_of_degree_le_degree_minpoly
  · exact invMinpolyCandidate_monic hx
  · exact invMinpolyCandidate_aeval_inv hx
  · rw [Polynomial.degree_eq_natDegree
          (invMinpolyCandidate_monic hx).ne_zero,
      invMinpolyCandidate_natDegree hx,
      Polynomial.degree_eq_natDegree
        (minpoly.monic (IsIntegral.of_finite K x⁻¹)).ne_zero,
      minpoly_inv_natDegree_eq]

lemma reverse_nextCoeff_eq_coeff_one
    {K : Type*} [Field K] {P : Polynomial K}
    (hdeg : 0 < P.natDegree) (hc : P.coeff 0 ≠ 0) :
    P.reverse.nextCoeff = P.coeff 1 := by
  have hrevdeg : P.reverse.natDegree = P.natDegree := by
    rw [Polynomial.reverse_natDegree,
      (Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc))]
    omega
  rw [Polynomial.nextCoeff_of_natDegree_pos
    (by simpa [hrevdeg] using hdeg)]
  rw [hrevdeg, Polynomial.coeff_reverse]
  rw [Polynomial.revAt_le (Nat.sub_le _ _)]
  have hcalc : P.natDegree - (P.natDegree - 1) = 1 := by omega
  rw [hcalc]

theorem minpoly_inv_nextCoeff_eq_coeff_one_div_coeff_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    (minpoly K x⁻¹).nextCoeff =
      (minpoly K x).coeff 1 / (minpoly K x).coeff 0 := by
  let P := minpoly K x
  have hc : P.coeff 0 ≠ 0 :=
    minpoly_coeff_zero_ne_zero_of_ne_zero hx
  have hdeg : 0 < P.natDegree :=
    minpoly.natDegree_pos (IsIntegral.of_finite K x)
  rw [minpoly_inv_eq_normalized_reverse hx]
  unfold invMinpolyCandidate
  rw [Polynomial.nextCoeff_C_mul,
    reverse_nextCoeff_eq_coeff_one hdeg hc]
  simp [P, div_eq_mul_inv, mul_comm]

end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.ClassValue =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Trace characters of polynomial classes

Relates extension-field trace characters to values on polynomial classes. The
underlying construction follows Carlitz (1969).
-/

namespace KloostermanWeil.Carlitz

open Polynomial

lemma trace_carlitz_arg
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (t : K) {x : L} (hx : x ≠ 0) :
    Algebra.trace K L
        (x + algebraMap K L t * x⁻¹) =
      (Module.finrank (IntermediateField.adjoin K ({x} : Set L)) L : K) *
        (-(minpoly K x).nextCoeff -
          t * ((minpoly K x).coeff 1 / (minpoly K x).coeff 0)) := by
  have hxtrace :=
    trace_eq_finrank_mul_minpoly_nextCoeff (K := K) x
  have hinvtrace :=
    trace_eq_finrank_mul_minpoly_nextCoeff (K := K) x⁻¹
  have hfin :
      Module.finrank (IntermediateField.adjoin K ({x⁻¹} : Set L)) L =
        Module.finrank (IntermediateField.adjoin K ({x} : Set L)) L := by
    rw [adjoin_inv_eq_adjoin]
  have hnext :=
    minpoly_inv_nextCoeff_eq_coeff_one_div_coeff_zero
      (K := K) (L := L) hx
  rw [map_add]
  rw [show algebraMap K L t * x⁻¹ = t • x⁻¹ by
    rw [Algebra.smul_def]]
  rw [map_smul]
  rw [hxtrace, hinvtrace, hfin, hnext]
  ring

theorem psiExt_carlitz_arg_eq_etaPoly_pow
    (p n : ℕ) [Fact p.Prime]
    (t : Fp p) {x : Ext p n} (hx : x ≠ 0) :
    psiExt p n
        (x + algebraMap (Fp p) (Ext p n) t * x⁻¹) =
      KloostermanWeil.Dickson.etaPoly p t (minpoly (Fp p) x) ^
        Module.finrank
          (IntermediateField.adjoin (Fp p) ({x} : Set (Ext p n)))
          (Ext p n) := by
  have hc :
      (minpoly (Fp p) x).coeff 0 ≠ 0 :=
    minpoly_coeff_zero_ne_zero_of_ne_zero hx
  rw [show psiExt p n
      (x + algebraMap (Fp p) (Ext p n) t * x⁻¹) =
      ZMod.stdAddChar
        (Algebra.trace (Fp p) (Ext p n)
          (x + algebraMap (Fp p) (Ext p n) t * x⁻¹)) by rfl]
  rw [trace_carlitz_arg t hx]
  unfold KloostermanWeil.Dickson.etaPoly
  rw [if_neg hc]
  simpa [nsmul_eq_mul] using
    (AddChar.map_nsmul_eq_pow
      ZMod.stdAddChar
      (Module.finrank
        (IntermediateField.adjoin (Fp p) ({x} : Set (Ext p n)))
        (Ext p n))
      (-(minpoly (Fp p) x).nextCoeff -
        t * ((minpoly (Fp p) x).coeff 1 /
          (minpoly (Fp p) x).coeff 0)))

end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.ConjugateDecomposition =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Conjugate decomposition

Decomposes sums into Frobenius-conjugate classes in the extension-field argument of
Carlitz (1969).
-/

namespace KloostermanWeil.Carlitz

open Polynomial

/-- Partition an algebra extension into its conjugacy classes over the base field. -/
noncomputable def conjSigmaEquiv
    (F L : Type*) [Field F] [Field L] [Algebra F L] :
    (Σ c : ConjRootClass F L, c.carrier) ≃ L where
  toFun z := z.2.1
  invFun x := ⟨ConjRootClass.mk F x, ⟨x, rfl⟩⟩
  left_inv z := by
    rcases z with ⟨c, ⟨x, hx⟩⟩
    have hc : ConjRootClass.mk F x = c :=
      ConjRootClass.mem_carrier.mp hx
    subst c
    rfl
  right_inv x := rfl

theorem sum_eq_sum_conjRootClass
    {F L M : Type*} [Field F] [Field L] [Algebra F L]
    [Fintype L] [Fintype (ConjRootClass F L)]
    [∀ c : ConjRootClass F L, Fintype c.carrier]
    [AddCommMonoid M] (f : L → M) :
    (∑ x : L, f x) =
      ∑ c : ConjRootClass F L, ∑ x : c.carrier, f x.1 := by
  classical
  symm
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv (conjSigmaEquiv F L)
    (fun z => f z.2.1) f (fun _ => rfl)

end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.ClassGhost =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Conjugacy-class ghost sums

Conjugate polynomial classes and ghost sums used in the Carlitz recurrence. The
extension-sum method is from Carlitz (1969); the class decomposition is formalized
here.
-/

namespace KloostermanWeil.Carlitz

open Polynomial

lemma conjCarrier_card_eq_minpoly_natDegree
    (p n : ℕ) [Fact p.Prime]
    (c : ConjRootClass (Fp p) (Ext p n))
    [Fintype c.carrier] :
    Fintype.card c.carrier = c.minpoly.natDegree := by
  let e : c.carrier ≃ c.minpoly.rootSet (Ext p n) := {
    toFun x := ⟨x.1, by
      rw [c.rootSet_minpoly_eq_carrier]
      exact x.2⟩
    invFun x := ⟨x.1, by
      rw [← c.rootSet_minpoly_eq_carrier]
      exact x.2⟩
    left_inv x := by apply Subtype.ext; rfl
    right_inv x := by apply Subtype.ext; rfl
  }
  calc
    Fintype.card c.carrier =
        Fintype.card (c.minpoly.rootSet (Ext p n)) :=
      Fintype.card_congr e
    _ = c.minpoly.natDegree :=
      Polynomial.card_rootSet_eq_natDegree
        c.separable_minpoly c.splits_minpoly

lemma minpoly_eq_class_minpoly
    (p n : ℕ) [Fact p.Prime]
    {c : ConjRootClass (Fp p) (Ext p n)}
    (y : c.carrier) :
    minpoly (Fp p) (y : Ext p n) = c.minpoly := by
  have hy : ConjRootClass.mk (Fp p) (y : Ext p n) = c :=
    ConjRootClass.mem_carrier.mp y.2
  calc
    minpoly (Fp p) (y : Ext p n) =
        (ConjRootClass.mk (Fp p) (y : Ext p n)).minpoly := by
      symm
      exact ConjRootClass.minpoly_mk (K := Fp p) (y : Ext p n)
    _ = c.minpoly := congrArg ConjRootClass.minpoly hy

lemma relative_finrank_eq_total_div_classDegree
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    {c : ConjRootClass (Fp p) (Ext p n)}
    (y : c.carrier) :
    Module.finrank
        (IntermediateField.adjoin (Fp p) ({(y : Ext p n)} : Set (Ext p n)))
        (Ext p n) =
      n / c.minpoly.natDegree := by
  let M :=
    IntermediateField.adjoin (Fp p) ({(y : Ext p n)} : Set (Ext p n))
  have hyint : IsIntegral (Fp p) (y : Ext p n) :=
    IsIntegral.of_finite (Fp p) (y : Ext p n)
  have hbase :
      Module.finrank (Fp p) M = c.minpoly.natDegree := by
    calc
      Module.finrank (Fp p) M =
          (minpoly (Fp p) (y : Ext p n)).natDegree :=
        IntermediateField.adjoin.finrank hyint
      _ = c.minpoly.natDegree := by
        rw [minpoly_eq_class_minpoly p n y]
  have htotal :
      Module.finrank (Fp p) (Ext p n) = n :=
    GaloisField.finrank p (NeZero.ne n)
  have hdegpos : 0 < c.minpoly.natDegree := by
    rw [← minpoly_eq_class_minpoly p n y]
    exact minpoly.natDegree_pos hyint
  have hbase0 : Module.finrank (Fp p) M ≠ 0 := by
    rw [hbase]
    exact hdegpos.ne'
  have hcancel :=
    Module.finrank_div_finrank_cancel_left
      (Fp p) M (Ext p n) hbase0
  calc
    Module.finrank M (Ext p n) =
        Module.finrank (Fp p) (Ext p n) /
          Module.finrank (Fp p) M := hcancel.symm
    _ = n / c.minpoly.natDegree := by
      rw [htotal, hbase]

/-- The conjugacy-class expansion of the extension sum, weighted by class cardinality. -/
noncomputable def classGhost
    (p n : ℕ) [Fact p.Prime] (t : Fp p) : ℂ := by
  classical
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  exact ∑ c : ConjRootClass (Fp p) (Ext p n),
    if c = 0 then 0
    else (c.minpoly.natDegree : ℂ) *
      KloostermanWeil.Dickson.etaPoly p t c.minpoly ^
        (n / c.minpoly.natDegree)

theorem Kext_eq_classGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) :
    Kext p n t = classGhost p n t := by
  classical
  let := Fintype.ofFinite (Ext p n)
  let : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  let := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  unfold Kext classGhost
  rw [sum_eq_sum_conjRootClass
    (F := Fp p) (L := Ext p n) (M := ℂ)]
  apply Fintype.sum_congr
  intro c
  by_cases hc : c = 0
  · subst c
    rw [if_pos rfl]
    apply Fintype.sum_eq_zero
    intro y
    have hy0 : (y : Ext p n) = 0 :=
      (ConjRootClass.mk_eq_zero_iff (K := Fp p) (y : Ext p n)).mp y.2
    simp [hy0]
  · rw [if_neg hc]
    calc
      (∑ y : c.carrier,
          if (y : Ext p n) = 0 then 0
          else psiExt p n
            ((y : Ext p n) +
              algebraMap (Fp p) (Ext p n) t * (y : Ext p n)⁻¹)) =
        ∑ _y : c.carrier,
          KloostermanWeil.Dickson.etaPoly p t c.minpoly ^
            (n / c.minpoly.natDegree) := by
          apply Fintype.sum_congr
          intro y
          have hyne : (y : Ext p n) ≠ 0 := by
            intro hy0
            have hyc :
                ConjRootClass.mk (Fp p) (y : Ext p n) = c :=
              ConjRootClass.mem_carrier.mp y.2
            rw [hy0, ConjRootClass.mk_zero] at hyc
            exact hc hyc.symm
          rw [if_neg hyne]
          rw [psiExt_carlitz_arg_eq_etaPoly_pow p n t hyne]
          rw [minpoly_eq_class_minpoly p n y]
          rw [relative_finrank_eq_total_div_classDegree p n y]
      _ =
        (c.minpoly.natDegree : ℂ) *
          KloostermanWeil.Dickson.etaPoly p t c.minpoly ^
            (n / c.minpoly.natDegree) := by
          rw [← conjCarrier_card_eq_minpoly_natDegree p n c]
          simp [nsmul_eq_mul]

end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.RelevantIrreducibles =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Irreducibles in the generating identity

Organizes the irreducible polynomial factors that contribute to the Carlitz (1969)
generating-series construction.
-/

namespace KloostermanWeil.Carlitz

open Polynomial

/-- Monic irreducibles whose degree divides the extension degree. -/
def RelevantIrred
    (p n : ℕ) [Fact p.Prime] :=
  {P : Polynomial (Fp p) //
    P.Monic ∧ Irreducible P ∧ P.natDegree ∣ n}

/-- Associate to a conjugacy class its monic irreducible minimal polynomial. -/
noncomputable def classToRelevant
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c : ConjRootClass (Fp p) (Ext p n)) :
    RelevantIrred p n := by
  refine ⟨c.minpoly, c.monic_minpoly, c.irreducible_minpoly, ?_⟩
  have hd :
      c.minpoly.natDegree ∣
        Module.finrank (Fp p) (Ext p n) := by
    induction c with
    | h x =>
        simpa [ConjRootClass.minpoly_mk] using
          (minpoly.degree_dvd (IsIntegral.of_finite (Fp p) x))
  rw [GaloisField.finrank p (NeZero.ne n)] at hd
  exact hd

lemma classToRelevant_injective
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Function.Injective (classToRelevant p n) := by
  intro c d h
  apply ConjRootClass.minpoly_injective
  exact congrArg Subtype.val h

lemma classToRelevant_surjective
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Function.Surjective (classToRelevant p n) := by
  intro P
  rcases P with ⟨P, hmonic, hirr, hdeg⟩
  let : Fact (Irreducible P) := ⟨hirr⟩
  let KP := AdjoinRoot P
  have hfinK :
      Module.finrank (Fp p) KP = P.natDegree := by
    exact finrank_quotient_span_eq_natDegree
  have hfinL :
      Module.finrank (Fp p) (Ext p n) = n :=
    GaloisField.finrank p (NeZero.ne n)
  have hdvd :
      Module.finrank (Fp p) KP ∣
        Module.finrank (Fp p) (Ext p n) := by
    rw [hfinK, hfinL]
    exact hdeg
  obtain ⟨phi⟩ :=
    FiniteField.nonempty_algHom_of_finrank_dvd
      (F := Fp p) (K := KP) (L := Ext p n) hdvd
  let x : Ext p n := phi (AdjoinRoot.root P)
  have hx : Polynomial.aeval x P = 0 := by
    have htransport :=
      Polynomial.hom_eval₂
        P (AdjoinRoot.of P) phi.toRingHom (AdjoinRoot.root P)
    rw [AdjoinRoot.eval₂_root, map_zero] at htransport
    have hcomp :
        phi.toRingHom.comp (AdjoinRoot.of P) =
          algebraMap (Fp p) (Ext p n) := by
      ext a
      exact phi.commutes a
    rw [hcomp] at htransport
    exact htransport.symm
  let c := ConjRootClass.mk (Fp p) x
  refine ⟨c, ?_⟩
  apply Subtype.ext
  change c.minpoly = P
  rw [ConjRootClass.minpoly_mk]
  exact (minpoly.eq_of_irreducible_of_monic hirr hx hmonic).symm

/-- Conjugacy classes in a finite extension parametrized by relevant irreducibles. -/
noncomputable def classRelevantEquiv
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    ConjRootClass (Fp p) (Ext p n) ≃ RelevantIrred p n :=
  Equiv.ofBijective (classToRelevant p n)
    ⟨classToRelevant_injective p n,
     classToRelevant_surjective p n⟩

end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.IrreducibleGhost =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Irreducible-class ghost sums

Expresses the extension sum using irreducible polynomial classes, in the Carlitz
(1969) recurrence framework.
-/

namespace KloostermanWeil.Carlitz

open Polynomial

/-- The extension-sum ghost component indexed by relevant irreducible polynomials. -/
noncomputable def irredGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) : ℂ := by
  classical
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  letI : Fintype (RelevantIrred p n) :=
    Fintype.ofEquiv
      (ConjRootClass (Fp p) (Ext p n))
      (classRelevantEquiv p n)
  exact ∑ P : RelevantIrred p n,
    (P.1.natDegree : ℂ) *
      KloostermanWeil.Dickson.etaPoly p t P.1 ^
        (n / P.1.natDegree)

lemma minpoly_zero_class_eq_X
    (p n : ℕ) [Fact p.Prime] :
    (0 : ConjRootClass (Fp p) (Ext p n)).minpoly =
      (X : Polynomial (Fp p)) := by
  change minpoly (Fp p) (0 : Ext p n) = X
  simp

theorem classGhost_eq_irredGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) :
    classGhost p n t = irredGhost p n t := by
  classical
  let : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  let := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  let e := classRelevantEquiv p n
  let : Fintype (RelevantIrred p n) :=
    Fintype.ofEquiv
      (ConjRootClass (Fp p) (Ext p n)) e
  unfold classGhost irredGhost
  refine Fintype.sum_equiv e
    (fun c : ConjRootClass (Fp p) (Ext p n) =>
      if c = 0 then (0 : ℂ)
      else (c.minpoly.natDegree : ℂ) *
        KloostermanWeil.Dickson.etaPoly p t c.minpoly ^
          (n / c.minpoly.natDegree))
    (fun P : RelevantIrred p n =>
      (P.1.natDegree : ℂ) *
        KloostermanWeil.Dickson.etaPoly p t P.1 ^
          (n / P.1.natDegree)) ?_
  intro c
  change
    (if c = 0 then (0 : ℂ)
      else (c.minpoly.natDegree : ℂ) *
        KloostermanWeil.Dickson.etaPoly p t c.minpoly ^
          (n / c.minpoly.natDegree)) =
      (c.minpoly.natDegree : ℂ) *
        KloostermanWeil.Dickson.etaPoly p t c.minpoly ^
          (n / c.minpoly.natDegree)
  by_cases hc : c = 0
  · subst c
    rw [if_pos rfl, minpoly_zero_class_eq_X p n]
    simp [KloostermanWeil.Dickson.etaPoly, NeZero.ne n]
  · rw [if_neg hc]

theorem Kext_eq_irredGhost
    (p n : ℕ) [Fact p.Prime] [NeZero n] (t : Fp p) :
    Kext p n t = irredGhost p n t := by
  rw [Kext_eq_classGhost, classGhost_eq_irredGhost]

end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.NewtonIndex =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Indexing Newton sums

Finite indexing and coefficient identities for the Newton-sum recurrence associated
with Carlitz (1969).
-/

namespace KloostermanWeil.Carlitz

open Polynomial
open KloostermanWeil.Dickson

theorem prod_heq_of_heq
    {α α' β β' : Type}
    {a : α} {a' : α'} {b : β} {b' : β'}
    (ha : a ≍ a') (hb : b ≍ b') :
    (a,b) ≍ (a',b') := by
  cases ha
  cases hb
  rfl

theorem nested_sigma_heq
    {α : Type}
    {γ : α → Type}
    {δ : (a : α) → γ a → Type}
    {a a' : α} (ha : a = a')
    {q : γ a} {q' : γ a'}
    (hq : q ≍ q')
    {k : δ a q} {k' : δ a' q'}
    (hk : k ≍ k') :
    (Sigma.mk q k : Σ z : γ a, δ a z) ≍
      (Sigma.mk q' k' : Σ z : γ a', δ a' z) := by
  subst a'
  have hqe : q = q' := eq_of_heq hq
  subst q'
  have hke : k = k' := eq_of_heq hk
  subst k'
  rfl

noncomputable instance factorDataFintype
    (p n : ℕ) [Fact p.Prime] :
    Fintype (FactorData p n) :=
  Fintype.ofEquiv (Fin n → ZMod p) (coeffFactorEquiv p n)

noncomputable instance relevantIrredFintype
    (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Fintype (RelevantIrred p n) := by
  letI : Finite (ConjRootClass (Fp p) (Ext p n)) := by
    unfold ConjRootClass
    infer_instance
  letI := Fintype.ofFinite (ConjRootClass (Fp p) (Ext p n))
  exact Fintype.ofEquiv
    (ConjRootClass (Fp p) (Ext p n))
    (classRelevantEquiv p n)

/-- Factor data with a chosen irreducible factor and one occurrence of that factor. -/
abbrev PointedFactorData
    (p n : ℕ) [Fact p.Prime] :=
  Σ s : FactorData p n,
    Σ q : {q : Polynomial (ZMod p) // q ∈ s.1.toFinset},
      Fin (s.1.count q.1)

/-- An irreducible prime-power contribution together with complementary factor data. -/
abbrev PrimePowerDecomp
    (p n : ℕ) [Fact p.Prime] :=
  Σ j : Fin n,
    RelevantIrred p (j.1 + 1) ×
      FactorData p (n - (j.1 + 1))

/-- Insert the indicated irreducible power and mark its final occurrence. -/
noncomputable def primePowerToPointed
    (p n : ℕ) [Fact p.Prime] :
    PrimePowerDecomp p n → PointedFactorData p n := by
  rintro ⟨j, P, u⟩
  let d := P.1.natDegree
  have hdpos : 0 < d := P.2.2.1.natDegree_pos
  have hdvd : d ∣ j.1 + 1 := P.2.2.2
  let r := (j.1 + 1) / d
  have hrpos : 0 < r := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd (by omega) hdvd
    · exact hdpos
  have hrne : r ≠ 0 := Nat.ne_of_gt hrpos
  have hrd : r * d = j.1 + 1 := by
    dsimp [r]
    exact Nat.div_mul_cancel hdvd
  let sm : Multiset (Polynomial (ZMod p)) :=
    Multiset.replicate r P.1 + u.1
  have hfac :
      ∀ q ∈ sm, Irreducible q ∧ q.Monic := by
    intro q hq
    rcases Multiset.mem_add.mp hq with hq | hq
    · have hqp : q = P.1 :=
        (Multiset.mem_replicate.mp hq).2
      subst q
      exact ⟨P.2.2.1, P.2.1⟩
    · exact u.2.1 q hq
  have hdeg :
      (sm.map Polynomial.natDegree).sum = n := by
    dsimp [sm]
    simp only [Multiset.map_add, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_replicate]
    rw [Nat.nsmul_eq_mul, u.2.2, hrd]
    have hjle : j.1 + 1 ≤ n := by omega
    omega
  let s : FactorData p n := ⟨sm, hfac, hdeg⟩
  have hmem : P.1 ∈ s.1.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply Multiset.mem_add.mpr
    exact Or.inl (Multiset.mem_replicate.mpr ⟨hrne, rfl⟩)
  let qsub : {q : Polynomial (ZMod p) // q ∈ s.1.toFinset} :=
    ⟨P.1, hmem⟩
  have hcount : r - 1 < s.1.count P.1 := by
    dsimp [s, sm]
    rw [Multiset.count_add, Multiset.count_replicate_self]
    omega
  exact ⟨s, qsub, ⟨r - 1, hcount⟩⟩

/-- Remove the irreducible power ending at the marked occurrence. -/
noncomputable def pointedToPrimePower
    (p n : ℕ) [Fact p.Prime] :
    PointedFactorData p n → PrimePowerDecomp p n := by
  rintro ⟨s, qsub, k⟩
  let q := qsub.1
  have hq : q ∈ s.1 := by
    exact Multiset.mem_toFinset.mp qsub.2
  have hqfac := s.2.1 q hq
  have hdpos : 0 < q.natDegree := hqfac.1.natDegree_pos
  let r := k.1 + 1
  have hrcount : r ≤ s.1.count q := by
    simp [r, q]
  have hrep : Multiset.replicate r q ≤ s.1 :=
    Multiset.le_count_iff_replicate_le.mp hrcount
  let um : Multiset (Polynomial (ZMod p)) :=
    s.1 - Multiset.replicate r q
  have hadd : Multiset.replicate r q + um = s.1 := by
    dsimp [um]
    exact add_tsub_cancel_of_le hrep
  have hjle : r * q.natDegree ≤ n := by
    have hsdeg := s.2.2
    rw [← hadd] at hsdeg
    simp only [Multiset.map_add, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_replicate,
      Nat.nsmul_eq_mul] at hsdeg
    omega
  have hjpos : 0 < r * q.natDegree := Nat.mul_pos (by
    dsimp [r]; omega) hdpos
  let jval := r * q.natDegree
  let j : Fin n := ⟨jval - 1, by
    dsimp [jval]
    omega⟩
  have hj1 : j.1 + 1 = jval := by
    dsimp [j, jval]
    omega
  let P : RelevantIrred p (j.1 + 1) := by
    refine ⟨q, hqfac.2, hqfac.1, ?_⟩
    rw [hj1]
    exact dvd_mul_left q.natDegree r
  have hufac :
      ∀ a ∈ um, Irreducible a ∧ a.Monic := by
    intro a ha
    have ha' : a ∈ s.1 := by
      rw [← hadd]
      exact Multiset.mem_add.mpr (Or.inr ha)
    exact s.2.1 a ha'
  have hudeg :
      (um.map Polynomial.natDegree).sum =
        n - (j.1 + 1) := by
    have hsdeg := s.2.2
    rw [← hadd] at hsdeg
    simp only [Multiset.map_add, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_replicate,
      Nat.nsmul_eq_mul] at hsdeg
    rw [hj1]
    omega
  let u : FactorData p (n - (j.1 + 1)) :=
    ⟨um, hufac, hudeg⟩
  exact ⟨j, P, u⟩

theorem pointed_primePower_left
    (p n : ℕ) [Fact p.Prime]
    (z : PrimePowerDecomp p n) :
    pointedToPrimePower p n (primePowerToPointed p n z) = z := by
  rcases z with ⟨j, P, u⟩
  let out :=
    pointedToPrimePower p n
      (primePowerToPointed p n ⟨j, (P, u)⟩)
  have hdpos : 0 < P.1.natDegree := P.2.2.1.natDegree_pos
  have hdvd : P.1.natDegree ∣ j.1 + 1 := P.2.2.2
  have hqpos : 0 < (j.1 + 1) / P.1.natDegree := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd (by omega) hdvd
    · exact hdpos
  have hqone : 1 ≤ (j.1 + 1) / P.1.natDegree := by omega
  have hmul :
      ((j.1 + 1) / P.1.natDegree) * P.1.natDegree = j.1 + 1 :=
    Nat.div_mul_cancel hdvd
  have hidx :
      (((j.1 + 1) / P.1.natDegree - 1 + 1) *
          P.1.natDegree) - 1 = j.1 := by
    rw [Nat.sub_add_cancel hqone, hmul]
    omega
  have hidx1 :
      ((((j.1 + 1) / P.1.natDegree - 1 + 1) *
          P.1.natDegree) - 1) + 1 = j.1 + 1 := by
    rw [hidx]
  have hres :
      (Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 + u.1) -
          Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 = u.1 := by
    exact add_tsub_cancel_left _ _
  have hrepQ :
      Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 =
        P.1 ::ₘ Multiset.replicate
          ((j.1 + 1) / P.1.natDegree - 1) P.1 := by
    calc
      Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 =
          Multiset.replicate
            (((j.1 + 1) / P.1.natDegree - 1) + 1) P.1 := by
              rw [Nat.sub_add_cancel hqone]
      _ = _ := Multiset.replicate_succ _ _
  have hres' :
      (Multiset.replicate ((j.1 + 1) / P.1.natDegree) P.1 + u.1).erase P.1 -
          Multiset.replicate ((j.1 + 1) / P.1.natDegree - 1) P.1 = u.1 := by
    simp [hrepQ]
  have hj : out.1 = j := by
    apply Fin.ext
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower,
      Nat.sub_add_cancel hqone, hmul]
  have hPval : out.2.1.1 = P.1 := by
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower]
  have hUval : out.2.2.1 = u.1 := by
    dsimp [out]
    simpa [primePowerToPointed, pointedToPrimePower,
      Nat.sub_add_cancel hqone, hmul, hidx, hidx1] using hres'
  have hjval : out.1.1 = j.1 := congrArg Fin.val hj
  have hpPred :
      ∀ Q : Polynomial (ZMod p),
        (Q.Monic ∧ Irreducible Q ∧ Q.natDegree ∣ out.1.1 + 1) ↔
        (Q.Monic ∧ Irreducible Q ∧ Q.natDegree ∣ j.1 + 1) := by
    intro Q
    rw [hjval]
  have huPred :
      ∀ sm : Multiset (Polynomial (ZMod p)),
        ((∀ q ∈ sm, Irreducible q ∧ q.Monic) ∧
          (sm.map Polynomial.natDegree).sum = n - (out.1.1 + 1)) ↔
        ((∀ q ∈ sm, Irreducible q ∧ q.Monic) ∧
          (sm.map Polynomial.natDegree).sum = n - (j.1 + 1)) := by
    intro sm
    rw [hjval]
  have hP : out.2.1 ≍ P := by
    exact (Subtype.heq_iff_coe_eq hpPred).2 hPval
  have hU : out.2.2 ≍ u := by
    exact (Subtype.heq_iff_coe_eq huPred).2 hUval
  have hsnd : out.2 ≍ (P, u) :=
    prod_heq_of_heq hP hU
  exact Sigma.ext hj hsnd

theorem primePower_pointed_left
    (p n : ℕ) [Fact p.Prime]
    (z : PointedFactorData p n) :
    primePowerToPointed p n (pointedToPrimePower p n z) = z := by
  rcases z with ⟨s, q, k⟩
  let out :=
    primePowerToPointed p n
      (pointedToPrimePower p n ⟨s, ⟨q, k⟩⟩)
  have hqmem : q.1 ∈ s.1 :=
    Multiset.mem_toFinset.mp q.2
  have hdpos : 0 < q.1.natDegree :=
    (s.2.1 q.1 hqmem).1.natDegree_pos
  have hrcount : k.1 + 1 ≤ s.1.count q.1 :=
    Nat.succ_le_of_lt k.2
  have hrep : Multiset.replicate (k.1 + 1) q.1 ≤ s.1 :=
    Multiset.le_count_iff_replicate_le.mp hrcount
  have hcancel :
      Multiset.replicate (k.1 + 1) q.1 +
          (s.1 - Multiset.replicate (k.1 + 1) q.1) = s.1 :=
    add_tsub_cancel_of_le hrep
  have hprodpos : 0 < (k.1 + 1) * q.1.natDegree :=
    Nat.mul_pos (by omega) hdpos
  have hsubadd :
      (k.1 + 1) * q.1.natDegree - 1 + 1 =
        (k.1 + 1) * q.1.natDegree :=
    Nat.sub_add_cancel (by omega)
  have hdiv :
      ((k.1 + 1) * q.1.natDegree) / q.1.natDegree =
        k.1 + 1 := by
    simpa [Nat.mul_comm] using Nat.mul_div_right (k.1 + 1) hdpos
  have hidx :
      (((k.1 + 1) * q.1.natDegree - 1 + 1) /
          q.1.natDegree) - 1 = k.1 := by
    rw [hsubadd, hdiv]
    omega
  have hsval :
      Multiset.replicate
          (((k.1 + 1) * q.1.natDegree - 1 + 1) /
            q.1.natDegree) q.1 +
        (s.1 - q.1 ::ₘ Multiset.replicate k.1 q.1) = s.1 := by
    rw [hsubadd, hdiv]
    simpa [Multiset.replicate_succ] using hcancel
  have hs : out.1 = s := by
    apply Subtype.ext
    dsimp [out]
    simpa [primePowerToPointed, pointedToPrimePower,
      hsubadd, hdiv, hidx] using hsval
  have hqval : out.2.1.1 = q.1 := by
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower, hsubadd, hdiv]
  have hkval : out.2.2.1 = k.1 := by
    dsimp [out]
    simp [primePowerToPointed, pointedToPrimePower, hsubadd, hdiv]
  have hsvalFD : out.1.1 = s.1 := congrArg Subtype.val hs
  have hqPred :
      ∀ a : Polynomial (ZMod p),
        a ∈ out.1.1.toFinset ↔ a ∈ s.1.toFinset := by
    intro a
    rw [hsvalFD]
  have hQ : out.2.1 ≍ q := by
    exact (Subtype.heq_iff_coe_eq hqPred).2 hqval
  have hcount :
      out.1.1.count out.2.1.1 = s.1.count q.1 := by
    rw [hqval, hsvalFD]
  have hkPred :
      ∀ i : ℕ,
        i < out.1.1.count out.2.1.1 ↔
          i < s.1.count q.1 := by
    intro i
    rw [hcount]
  have hK : out.2.2 ≍ k := by
    exact (Fin.heq_ext_iff hcount).2 hkval
  have hsnd : out.2 ≍
      (⟨q, k⟩ :
        Σ q' : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          Fin (s.1.count q'.1)) :=
    @nested_sigma_heq
      (FactorData p n)
      (fun ss => {a : Polynomial (ZMod p) // a ∈ ss.1.toFinset})
      (fun ss qq => Fin (ss.1.count qq.1))
      out.1 s hs
      out.2.1 q hQ
      out.2.2 k hK
  exact Sigma.ext hs hsnd

/-- Reindex prime-power contributions as factor multisets with a marked occurrence. -/
noncomputable def primePowerPointedEquiv
    (p n : ℕ) [Fact p.Prime] :
    PrimePowerDecomp p n ≃ PointedFactorData p n where
  toFun := primePowerToPointed p n
  invFun := pointedToPrimePower p n
  left_inv := pointed_primePower_left p n
  right_inv := primePower_pointed_left p n

end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.NewtonSum =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Newton sums for the recurrence

Newton identities connecting polynomial coefficients and power sums. The algebra is
standard; its indexing here serves the Carlitz (1969) construction.
-/

namespace KloostermanWeil.Carlitz

open Polynomial
open KloostermanWeil.Dickson

/-- The degree-weighted character contribution of an irreducible prime power. -/
noncomputable def primePowerWeight
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (z : PrimePowerDecomp p n) : ℂ :=
  let j := z.1
  let P := z.2.1
  let u := z.2.2
  (P.1.natDegree : ℂ) *
    etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree) *
      factorWeight p t u

/-- The factor weight multiplied by the degree of the marked irreducible. -/
noncomputable def pointedWeight
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (z : PointedFactorData p n) : ℂ :=
  (z.2.1.1.natDegree : ℂ) * factorWeight p t z.1

theorem pointedWeight_primePowerToPointed
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (z : PrimePowerDecomp p n) :
    pointedWeight p n t (primePowerToPointed p n z) =
      primePowerWeight p n t z := by
  rcases z with ⟨j, P, u⟩
  unfold pointedWeight primePowerWeight
  simp [primePowerToPointed, factorWeight,
    Multiset.map_add, Multiset.map_replicate,
    Multiset.prod_add, Multiset.prod_replicate,
    mul_assoc]

open Polynomial
open KloostermanWeil.Dickson

theorem sum_count_natDegree
    {p : ℕ} (s : Multiset (Polynomial (ZMod p))) :
    ∑ q ∈ s.toFinset, s.count q * q.natDegree =
      (s.map Polynomial.natDegree).sum := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      by_cases ha : a ∈ s
      · have hfin : (a ::ₘ s).toFinset = s.toFinset := by
          ext q
          simp [ha]
        rw [hfin]
        calc
          ∑ q ∈ s.toFinset, (a ::ₘ s).count q * q.natDegree =
              ∑ q ∈ s.toFinset,
                (s.count q + if q = a then 1 else 0) * q.natDegree := by
                  apply Finset.sum_congr rfl
                  intro q hq
                  rw [Multiset.count_cons]
          _ = (∑ q ∈ s.toFinset, s.count q * q.natDegree) +
                a.natDegree := by
                  simp only [add_mul]
                  rw [Finset.sum_add_distrib]
                  have hamem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
                  simp [hamem]
          _ = (s.map Polynomial.natDegree).sum + a.natDegree := by
                  rw [ih]
          _ = ((a ::ₘ s).map Polynomial.natDegree).sum := by
                  simp [add_comm]
      · have hfin : (a ::ₘ s).toFinset = insert a s.toFinset := by
          ext q
          simp
        rw [hfin, Finset.sum_insert]
        · have hsum :
              ∑ x ∈ s.toFinset, (a ::ₘ s).count x * x.natDegree =
                ∑ x ∈ s.toFinset, s.count x * x.natDegree := by
            apply Finset.sum_congr rfl
            intro x hx
            have hxa : x ≠ a := by
              intro h
              subst x
              exact ha (Multiset.mem_toFinset.mp hx)
            simp [hxa]
          rw [hsum, ih]
          simp [ha, add_comm]
        · simpa using ha

theorem pointedFiber_sum
    (p n : ℕ) [Fact p.Prime] (t : ZMod p)
    (s : FactorData p n) :
    (∑ z :
        (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          Fin (s.1.count q.1)),
      (z.1.1.natDegree : ℂ) * factorWeight p t s) =
      (n : ℂ) * factorWeight p t s := by
  classical
  have hsplit :
      (∑ z :
          (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
            Fin (s.1.count q.1)),
        (z.1.1.natDegree : ℂ) * factorWeight p t s) =
        ∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          ∑ _k : Fin (s.1.count q.1),
            (q.1.natDegree : ℂ) * factorWeight p t s := by
    simpa using
      (Fintype.sum_sigma'
        (fun (q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset})
          (_k : Fin (s.1.count q.1)) =>
            (q.1.natDegree : ℂ) * factorWeight p t s))
  have hqsum :
      (∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
        (s.1.count q.1 : ℂ) * (q.1.natDegree : ℂ)) = (n : ℂ) := by
    let S := s.1.toFinset
    let f : Polynomial (ZMod p) → ℂ :=
      fun q => (s.1.count q : ℂ) * (q.natDegree : ℂ)
    change (∑ q : S, f q.1) = (n : ℂ)
    rw [show (Finset.univ : Finset S) = S.attach from Finset.univ_eq_attach S]
    rw [Finset.sum_attach]
    dsimp [S, f]
    have hdeg := sum_count_natDegree s.1
    rw [s.2.2] at hdeg
    exact_mod_cast hdeg
  calc
    (∑ z :
        (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          Fin (s.1.count q.1)),
      (z.1.1.natDegree : ℂ) * factorWeight p t s) =
      ∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
        ∑ _k : Fin (s.1.count q.1),
          (q.1.natDegree : ℂ) * factorWeight p t s := hsplit
    _ =
      ∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
        ((s.1.count q.1 : ℂ) * (q.1.natDegree : ℂ)) *
          factorWeight p t s := by
            apply Fintype.sum_congr
            intro q
            simp [nsmul_eq_mul]
            ring
    _ = (∑ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
          (s.1.count q.1 : ℂ) * (q.1.natDegree : ℂ)) *
        factorWeight p t s := by
          rw [Finset.sum_mul]
    _ = (n : ℂ) * factorWeight p t s := by rw [hqsum]

open Polynomial
open KloostermanWeil.Dickson

theorem sum_primePowerWeight_eq_sum_pointedWeight
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (∑ z : PrimePowerDecomp p n, primePowerWeight p n t z) =
      ∑ z : PointedFactorData p n, pointedWeight p n t z := by
  classical
  exact Fintype.sum_equiv
    (primePowerPointedEquiv p n)
    (primePowerWeight p n t)
    (pointedWeight p n t)
    (fun z => (pointedWeight_primePowerToPointed p n t z).symm)

theorem sum_pointedWeight_eq_n_mul_A
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (∑ z : PointedFactorData p n, pointedWeight p n t z) =
      (n : ℂ) * A p t n := by
  classical
  have hsplit :
      (∑ z : PointedFactorData p n, pointedWeight p n t z) =
        ∑ s : FactorData p n,
          ∑ z :
            (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
              Fin (s.1.count q.1)),
            (z.1.1.natDegree : ℂ) * factorWeight p t s := by
    simpa [pointedWeight] using
      (Fintype.sum_sigma'
        (fun (s : FactorData p n)
          (z :
            (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
              Fin (s.1.count q.1))) =>
            (z.1.1.natDegree : ℂ) * factorWeight p t s))
  calc
    (∑ z : PointedFactorData p n, pointedWeight p n t z) =
        ∑ s : FactorData p n,
          ∑ z :
            (Σ q : {a : Polynomial (ZMod p) // a ∈ s.1.toFinset},
              Fin (s.1.count q.1)),
            (z.1.1.natDegree : ℂ) * factorWeight p t s := hsplit
    _ = ∑ s : FactorData p n,
          (n : ℂ) * factorWeight p t s := by
          apply Fintype.sum_congr
          intro s
          exact pointedFiber_sum p n t s
    _ = (n : ℂ) *
          (∑ s : FactorData p n, factorWeight p t s) := by
          rw [Finset.mul_sum]
    _ = (n : ℂ) * A p t n := by
          rw [A_eq_factorData_sum]

theorem sum_primePowerWeight_eq_ghost_convolution
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (∑ z : PrimePowerDecomp p n, primePowerWeight p n t z) =
      ∑ j : Fin n,
        irredGhost p (j.1 + 1) t *
          A p t (n - (j.1 + 1)) := by
  classical
  have hsplit :
      (∑ z : PrimePowerDecomp p n, primePowerWeight p n t z) =
        ∑ j : Fin n,
          ∑ pu :
            RelevantIrred p (j.1 + 1) ×
              FactorData p (n - (j.1 + 1)),
            primePowerWeight p n t ⟨j, pu⟩ := by
    simpa using
      (Fintype.sum_sigma'
        (fun (j : Fin n)
          (pu :
            RelevantIrred p (j.1 + 1) ×
              FactorData p (n - (j.1 + 1))) =>
            primePowerWeight p n t ⟨j, pu⟩))
  rw [hsplit]
  apply Fintype.sum_congr
  intro j
  rw [Fintype.sum_prod_type]
  change
    (∑ P : RelevantIrred p (j.1 + 1),
      ∑ u : FactorData p (n - (j.1 + 1)),
        (P.1.natDegree : ℂ) *
          etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree) *
            factorWeight p t u) =
      irredGhost p (j.1 + 1) t *
        A p t (n - (j.1 + 1))
  calc
    (∑ P : RelevantIrred p (j.1 + 1),
      ∑ u : FactorData p (n - (j.1 + 1)),
        (P.1.natDegree : ℂ) *
          etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree) *
            factorWeight p t u) =
      ∑ P : RelevantIrred p (j.1 + 1),
        ((P.1.natDegree : ℂ) *
          etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree)) *
          (∑ u : FactorData p (n - (j.1 + 1)),
            factorWeight p t u) := by
              apply Fintype.sum_congr
              intro P
              rw [Finset.mul_sum]
    _ = (∑ P : RelevantIrred p (j.1 + 1),
          (P.1.natDegree : ℂ) *
            etaPoly p t P.1 ^ ((j.1 + 1) / P.1.natDegree)) *
        (∑ u : FactorData p (n - (j.1 + 1)),
          factorWeight p t u) := by
            rw [Finset.sum_mul]
    _ = irredGhost p (j.1 + 1) t *
        A p t (n - (j.1 + 1)) := by
          rw [A_eq_factorData_sum]
          rfl

open Polynomial
open KloostermanWeil.Dickson

theorem newton_irredGhost
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (n : ℂ) * A p t n =
      ∑ j : Fin n,
        irredGhost p (j.1 + 1) t *
          A p t (n - (j.1 + 1)) := by
  calc
    (n : ℂ) * A p t n =
        ∑ z : PointedFactorData p n, pointedWeight p n t z :=
      (sum_pointedWeight_eq_n_mul_A p n t).symm
    _ = ∑ z : PrimePowerDecomp p n, primePowerWeight p n t z :=
      (sum_primePowerWeight_eq_sum_pointedWeight p n t).symm
    _ = ∑ j : Fin n,
        irredGhost p (j.1 + 1) t *
          A p t (n - (j.1 + 1)) :=
      sum_primePowerWeight_eq_ghost_convolution p n t

theorem newton_Kext
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    (n : ℂ) * A p t n =
      ∑ j : Fin n,
        Kext p (j.1 + 1) t *
          A p t (n - (j.1 + 1)) := by
  rw [newton_irredGhost p n t]
  apply Fintype.sum_congr
  intro j
  rw [Kext_eq_irredGhost]

end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.GeneratingIdentity =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Extension-field generating identity

Derives the generating-series identity from the formal algebra and Newton sums,
following Carlitz (1969). The exact sign and trace normalization has not yet been
compared equation by equation with the original article.
-/

namespace KloostermanWeil.Carlitz

open PowerSeries
open KloostermanWeil.Dickson

/-- Total sequence wrapper: Carlitz sums live only in positive extension degree. -/
noncomputable def Kseq
    (p : ℕ) [Fact p.Prime] (t : Fp p) : ℕ → ℂ
  | 0 => 0
  | n + 1 =>
      letI : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
      Kext p (n + 1) t

@[simp] theorem Kseq_zero
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    Kseq p t 0 = 0 := rfl

@[simp] theorem Kseq_succ
    (p : ℕ) [Fact p.Prime] (t : Fp p) (n : ℕ) :
    Kseq p t (n + 1) = Kext p (n + 1) t := by
  rfl

/-- The formal generating series of the weighted monic-polynomial sums `A`. -/
noncomputable def LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => A p t n

@[simp] theorem coeff_LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) (n : ℕ) :
    coeff n (LSeriesA p t) = A p t n := by
  simp [LSeriesA]

@[simp] theorem constantCoeff_LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    constantCoeff (LSeriesA p t) = 1 := by
  change A p t 0 = 1
  exact A_zero_eq_one p t

theorem Kseq_one_eq_baseKloosterman
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    Kseq p t 1 = baseKloosterman p t := by
  rw [Kseq_succ]
  rw [Kext_one_eq_kloostermanSumPrime]
  simp [baseKloosterman, KloostermanWeil.kloostermanSumPrime]

theorem coeff_two_quadraticL_aux (K1 q : ℂ) :
    coeff 2 (quadraticL K1 q) = q := by
  have h := coeff_mul_quadraticL 1 K1 q 0
  simpa [coeff_one] using h

theorem LSeriesA_eq_quadratic
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    LSeriesA p t =
      quadraticL (Kseq p t 1) (p : ℂ) := by
  ext n
  rcases n with _ | _ | n
  · simp [LSeriesA, quadraticL, A_zero_eq_one]
  · rw [coeff_LSeriesA, A_one_eq_K]
    simp only [quadraticL, map_add, coeff_one, coeff_C_mul,
      coeff_X, coeff_X_pow]
    simpa using (Kseq_one_eq_baseKloosterman p t).symm
  · rcases n with _ | n
    · show coeff 2 (LSeriesA p t) = coeff 2 (quadraticL (Kseq p t 1) (p : ℂ))
      rw [coeff_LSeriesA, A_two_eq_card p ht, coeff_two_quadraticL_aux]
    · have hn3 : 3 ≤ n + 3 := by omega
      rw [show n + 1 + 1 + 1 = n + 3 by omega]
      rw [coeff_LSeriesA, A_eq_zero_of_three_le p (n + 3) hn3 t]
      rw [coeff_quadraticL_of_three_le _ _ hn3]

theorem derivative_KSeries_mul_LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    d⁄dX ℂ (KSeries (Kseq p t)) * LSeriesA p t =
      d⁄dX ℂ (LSeriesA p t) := by
  ext n
  rw [coeff_mul]
  calc
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      coeff ij.1 (d⁄dX ℂ (KSeries (Kseq p t))) *
        coeff ij.2 (LSeriesA p t)) =
      ∑ k ∈ Finset.range n.succ,
        coeff k (d⁄dX ℂ (KSeries (Kseq p t))) *
          coeff (n - k) (LSeriesA p t) := by
            exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j =>
                coeff i (d⁄dX ℂ (KSeries (Kseq p t))) *
                  coeff j (LSeriesA p t)) n
    _ = coeff n (d⁄dX ℂ (LSeriesA p t)) := by
      simp only [coeff_derivative_KSeries, coeff_LSeriesA]
      rw [coeff_derivative, coeff_LSeriesA]
      have hnewton := newton_Kext p (n + 1) t
      rw [← Fin.sum_univ_eq_sum_range]
      simpa [Kseq_succ, Nat.succ_eq_add_one, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm, mul_comm] using hnewton.symm

theorem generating_identity_with_LSeriesA
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    KSeries (Kseq p t) = logOf (LSeriesA p t) := by
  have hK :=
    derivative_KSeries_mul_LSeriesA p t
  have hlog :
      d⁄dX ℂ (logOf (LSeriesA p t)) * LSeriesA p t =
        d⁄dX ℂ (LSeriesA p t) :=
    derivative_logOf_mul_self (constantCoeff_LSeriesA p t)
  have hunit : IsUnit (LSeriesA p t) :=
    isUnit_iff_constantCoeff.mpr (by simp)
  have hder :
      d⁄dX ℂ (KSeries (Kseq p t)) =
        d⁄dX ℂ (logOf (LSeriesA p t)) :=
    hunit.mul_right_cancel (hK.trans hlog.symm)
  ext n
  rcases n with _ | n
  · simp [KSeries, constantCoeff_logOf (constantCoeff_LSeriesA p t)]
  · have hc := congrArg (coeff n) hder
    rw [coeff_derivative, coeff_derivative] at hc
    have hn0 : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    have hn : (n : ℂ) + 1 ≠ 0 := by
      simpa using hn0
    exact mul_right_cancel₀ hn hc

/-- Carlitz generating-series identity in the exact prime-modulus Kloosterman
normalization. -/
theorem carlitz_generating_identity
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    KSeries (Kseq p t) =
      logOf (quadraticL (Kseq p t 1) (p : ℂ)) := by
  rw [generating_identity_with_LSeriesA p t,
    LSeriesA_eq_quadratic p ht]

end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Carlitz.RecurrencePackage =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# The Carlitz spectral recurrence

Derives the quadratic recurrence and its first terms. See Carlitz (1969) and the
two-root formulation in Harcos (2015), introduction (2).
-/

namespace KloostermanWeil.Carlitz

open PowerSeries
open KloostermanWeil.Dickson

/-- Normalization of the degree-one Carlitz sum. -/
theorem carlitzK1_eq_primeKloosterman
    (p : ℕ) [Fact p.Prime] (t : Fp p) :
    Kseq p t 1 = KloostermanWeil.kloostermanSumPrime p t 1 := by
  rw [Kseq_succ, Kext_one_eq_kloostermanSumPrime]

/-- Carlitz three-term recurrence in prime-modulus normalization. -/
theorem carlitz_recurrence
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    ∀ n : ℕ, 1 ≤ n →
      Kseq p t (n + 2) +
        Kseq p t 1 * Kseq p t (n + 1) +
        (p : ℂ) * Kseq p t n = 0 := by
  exact recurrence_of_generating_identity
    (Kseq p t) (p : ℂ) (carlitz_generating_identity p ht)

/-- Spectral-root representation of the Carlitz recurrence. -/
theorem carlitz_spectral_roots
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    ∃ α β : ℂ,
      α + β = -Kseq p t 1 ∧
      α * β = (p : ℂ) ∧
      ∀ n : ℕ, 1 ≤ n →
        Kseq p t n = -(α ^ n + β ^ n) := by
  exact exists_spectral_roots_of_generating_identity
    (Kseq p t) (p : ℂ) (carlitz_generating_identity p ht)

/-- Recurrence expressed in strictly positive extension degrees. -/
theorem carlitz_recurrence_Kext
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) (r : ℕ) :
    Kext p (r + 3) t +
      Kext p 1 t * Kext p (r + 2) t +
      (p : ℂ) * Kext p (r + 1) t = 0 := by
  have h := carlitz_recurrence p ht (r + 1) (by omega)
  simpa [Kseq_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Spectral-root representation in positive extension degrees. -/
theorem carlitz_spectral_roots_Kext
    (p : ℕ) [Fact p.Prime] {t : Fp p} (ht : t ≠ 0) :
    ∃ α β : ℂ,
      α + β = -Kext p 1 t ∧
      α * β = (p : ℂ) ∧
      ∀ r : ℕ,
        Kext p (r + 1) t = -(α ^ (r + 1) + β ^ (r + 1)) := by
  obtain ⟨α, β, hsum, hprod, hpow⟩ :=
    carlitz_spectral_roots p ht
  refine ⟨α, β, ?_, hprod, ?_⟩
  · simpa [Kseq_succ] using hsum
  · intro r
    simpa [Kseq_succ] using hpow (r + 1) (by omega)

end KloostermanWeil.Carlitz

end

-- ===== KloostermanWeil: Stepanov.CarlitzRoots =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Carlitz spectral roots

Connects the two spectral roots of the Carlitz recurrence to the formulation in Harcos
(2015), equation (2).
-/

namespace KloostermanWeil.Stepanov

open KloostermanWeil.Carlitz

/-- A chosen first spectral root for nonzero `t`, extended by zero at `t = 0`. -/
noncomputable def carlitzAlpha
    (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℂ :=
  if ht : t = 0 then 0
  else Classical.choose (carlitz_spectral_roots_Kext p ht)

/-- The matching second spectral root, extended by zero at `t = 0`. -/
noncomputable def carlitzBeta
    (p : ℕ) [Fact p.Prime] (t : ZMod p) : ℂ :=
  if ht : t = 0 then 0
  else Classical.choose (Classical.choose_spec
    (carlitz_spectral_roots_Kext p ht))

theorem carlitzAlpha_add_beta
    (p : ℕ) [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0) :
    carlitzAlpha p t + carlitzBeta p t = -Kext p 1 t := by
  simp only [carlitzAlpha, carlitzBeta, dif_neg ht]
  exact (Classical.choose_spec (Classical.choose_spec
    (carlitz_spectral_roots_Kext p ht))).1

theorem carlitzAlpha_mul_beta
    (p : ℕ) [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0) :
    carlitzAlpha p t * carlitzBeta p t = (p : ℂ) := by
  simp only [carlitzAlpha, carlitzBeta, dif_neg ht]
  exact (Classical.choose_spec (Classical.choose_spec
    (carlitz_spectral_roots_Kext p ht))).2.1

theorem Kext_eq_neg_root_power_sum
    (p : ℕ) [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0)
    (r : ℕ) :
    Kext p (r + 1) t =
      -(carlitzAlpha p t ^ (r + 1) +
        carlitzBeta p t ^ (r + 1)) := by
  simp only [carlitzAlpha, carlitzBeta, dif_neg ht]
  exact (Classical.choose_spec (Classical.choose_spec
    (carlitz_spectral_roots_Kext p ht))).2.2 r

theorem Kext_eq_neg_root_power_sum_pos
    (p n : ℕ) [Fact p.Prime] {t : ZMod p}
    (ht : t ≠ 0) (hn : n ≠ 0) :
    letI : NeZero n := ⟨hn⟩
    KloostermanWeil.Carlitz.Kext p n t =
      -(carlitzAlpha p t ^ n + carlitzBeta p t ^ n) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simpa [Nat.succ_eq_add_one] using
    Kext_eq_neg_root_power_sum p ht r

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.FiniteSum =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Finite spectral aggregates

Defines the finite sums linking spectral power sums and curve-point data. Reference:
Harcos (2015), equation (3).
-/

namespace KloostermanWeil.Stepanov

open scoped BigOperators
open KloostermanWeil.Carlitz

/-- Finite aggregate appearing in the Stepanov point-count argument.
For the specialized curve, this is identified with
`#C_n - p^n` exactly, with no asymptotic notation. -/
noncomputable def errorAggregate
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) : ℂ := by
  classical
  exact -1 +
    ∑ m : {m : ZMod p // m ≠ 0},
      Kseq p (m.1 ^ 2 * c) n

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.ArtinSchreier =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Trace fibers for the Kloosterman curve

Proves that the map `x ↦ x^p-x` has the prime field as kernel and the trace-zero
hyperplane as image. Each trace-zero fiber has exactly `p` points. Compare Harcos
(2015), equation (3).
-/

open scoped BigOperators

namespace KloostermanWeil.Stepanov

/-- The linear map `x ↦ x^p - x` on the degree-`n` finite field. -/
noncomputable def artinSchreierLinear (p n : ℕ) [Fact p.Prime] :
    GaloisField p n →ₗ[ZMod p] GaloisField p n :=
  (FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p n)).toLinearMap -
    LinearMap.id

theorem artinSchreierLinear_apply (p n : ℕ) [Fact p.Prime]
    (x : GaloisField p n) : artinSchreierLinear p n x = x ^ p - x := by
  simp [artinSchreierLinear]

theorem artin_trace_zero (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0)
    (x : GaloisField p n) :
    Algebra.trace (ZMod p) (GaloisField p n) (x ^ p - x) = 0 := by
  apply (FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p n))
  rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow]
  rw [GaloisField.finrank p hn, Nat.card_zmod]
  have hterm (i : ℕ) :
      (x ^ p - x) ^ (p ^ i) =
        x ^ (p ^ (i + 1)) - x ^ (p ^ i) := by
    change iterateFrobenius (GaloisField p n) p i (x ^ p - x) = _
    rw [map_sub]
    simp only [iterateFrobenius_def]
    congr 1
    rw [← pow_mul]
    congr 1
    simp [pow_succ, mul_comm]
  have hxp : x ^ p ^ n = x := by
    have := Fintype.ofFinite (GaloisField p n)
    have hc : Fintype.card (GaloisField p n) = p ^ n := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card p n hn
    rw [← hc]
    exact FiniteField.pow_card x
  simp_rw [hterm]
  calc
    (∑ i ∈ Finset.range n,
        (x ^ (p ^ (i + 1)) - x ^ (p ^ i))) =
        x ^ (p ^ n) - x ^ (p ^ 0) :=
      Finset.sum_range_sub (fun i => x ^ (p ^ i)) n
    _ = 0 := by rw [hxp]; simp

/-- The inclusion of the prime field into the kernel of `x ↦ x^p - x`. -/
noncomputable def artinKernelMap (p n : ℕ) [Fact p.Prime] :
    ZMod p →ₗ[ZMod p] (artinSchreierLinear p n).ker :=
  LinearMap.codRestrict (artinSchreierLinear p n).ker
    (Algebra.linearMap (ZMod p) (GaloisField p n)) (by
      intro r
      rw [LinearMap.mem_ker, artinSchreierLinear_apply,
        show (Algebra.linearMap (ZMod p) (GaloisField p n)) r =
          algebraMap (ZMod p) (GaloisField p n) r from rfl,
        ← (algebraMap (ZMod p) (GaloisField p n)).map_pow]
      simp)

theorem artinKernelMap_bijective (p n : ℕ) [Fact p.Prime] :
    Function.Bijective (artinKernelMap p n) := by
  constructor
  · intro a b hab
    apply FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p n)
    exact congrArg Subtype.val hab
  · intro x
    have hxpow : (x : GaloisField p n) ^ p = x := by
      have hx := x.property
      rw [LinearMap.mem_ker, artinSchreierLinear_apply, sub_eq_zero] at hx
      exact hx
    have hxbot : (x : GaloisField p n) ∈ (⊥ : Subfield (GaloisField p n)) :=
      (Subfield.mem_bot_iff_pow_eq_self (GaloisField p n) p).mpr hxpow
    obtain ⟨z, hz⟩ := (mem_bot_iff_intCast p (GaloisField p n)).mp hxbot
    refine ⟨(z : ZMod p), ?_⟩
    apply Subtype.ext
    change algebraMap (ZMod p) (GaloisField p n) (z : ZMod p) = x
    simpa using hz

/-- The prime field is linearly equivalent to the Artin–Schreier kernel. -/
noncomputable def artinKernelEquiv (p n : ℕ) [Fact p.Prime] :
    ZMod p ≃ₗ[ZMod p] (artinSchreierLinear p n).ker :=
  LinearEquiv.ofBijective (artinKernelMap p n)
    (artinKernelMap_bijective p n)

theorem finrank_artin_ker (p n : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (artinSchreierLinear p n).ker = 1 := by
  rw [← (artinKernelEquiv p n).finrank_eq]
  exact Module.finrank_self (ZMod p)

theorem artin_range_eq_trace_ker (p n : ℕ) [Fact p.Prime]
    (hn : n ≠ 0) :
    (artinSchreierLinear p n).range =
      (Algebra.trace (ZMod p) (GaloisField p n)).ker := by
  have hle : (artinSchreierLinear p n).range ≤
      (Algebra.trace (ZMod p) (GaloisField p n)).ker := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, artinSchreierLinear_apply]
    exact artin_trace_zero p n hn x
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hart := LinearMap.finrank_range_add_finrank_ker
    (artinSchreierLinear p n)
  rw [finrank_artin_ker, GaloisField.finrank p hn] at hart
  have htrange : (Algebra.trace (ZMod p) (GaloisField p n)).range = ⊤ :=
    LinearMap.range_eq_top.mpr
      (Algebra.trace_surjective (ZMod p) (GaloisField p n))
  have htr := LinearMap.finrank_range_add_finrank_ker
    (Algebra.trace (ZMod p) (GaloisField p n))
  rw [htrange, finrank_top, Module.finrank_self,
    GaloisField.finrank p hn] at htr
  omega

/-- The fiber of the Artin–Schreier linear map over `b`. -/
abbrev ArtinSchreierFiber (p n : ℕ) [Fact p.Prime]
    (b : GaloisField p n) :=
  {x : GaloisField p n // artinSchreierLinear p n x = b}

/-- Translation by a chosen preimage identifies a fiber with the kernel. -/
noncomputable def artinFiberEquivKernel (p n : ℕ) [Fact p.Prime]
    (b x₀ : GaloisField p n) (hx₀ : artinSchreierLinear p n x₀ = b) :
    (artinSchreierLinear p n).ker ≃ ArtinSchreierFiber p n b where
  toFun k := ⟨x₀ + k, by
    rw [map_add, hx₀, k.property, add_zero]⟩
  invFun y := ⟨y - x₀, by
    rw [LinearMap.mem_ker, map_sub, y.property, hx₀, sub_self]⟩
  left_inv k := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp

theorem card_artinSchreierFiber_of_trace_eq_zero
    (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0)
    (b : GaloisField p n)
    (hb : Algebra.trace (ZMod p) (GaloisField p n) b = 0) :
    Nat.card (ArtinSchreierFiber p n b) = p := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  rw [Nat.card_eq_fintype_card]
  have hmem : b ∈ (Algebra.trace (ZMod p) (GaloisField p n)).ker := by
    exact (LinearMap.mem_ker).mpr hb
  rw [← artin_range_eq_trace_ker p n hn] at hmem
  obtain ⟨x₀, hx₀⟩ := hmem
  calc
    Fintype.card (ArtinSchreierFiber p n b) =
      Fintype.card (artinSchreierLinear p n).ker :=
      Fintype.card_congr (artinFiberEquivKernel p n b x₀ hx₀).symm
    _ = Fintype.card (ZMod p) :=
      Fintype.card_congr (artinKernelEquiv p n).toEquiv.symm
    _ = p := ZMod.card p

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.CurveCount =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Counting points on a hyperelliptic curve

Relates points on `y² = f(x)` to quadratic-character sums and square/nonsquare fibers.
Compare Harcos (2015), equations (11)–(12), and Stepanov (1972).
-/

open scoped BigOperators

namespace KloostermanWeil.Stepanov

open Polynomial

/-- The finite set of affine points on `y² = f(x)`. -/
noncomputable def hyperellipticAffinePointFinset {F : Type*}
    [Field F] [Fintype F] (f : F[X]) : Finset (F × F) := by
  classical
  exact Finset.univ.filter fun z => z.2 ^ 2 = f.eval z.1

open Classical in
/-- Fiber decomposition of the affine point count. -/
theorem hyperellipticAffinePointFinset_card_fiber {F : Type*}
    [Field F] [Fintype F] (f : F[X]) :
    (hyperellipticAffinePointFinset f).card =
      ∑ x : F, (Finset.univ.filter fun y : F => y ^ 2 = f.eval x).card := by
  classical
  simp only [hyperellipticAffinePointFinset, Finset.card_filter,
    Fintype.sum_prod_type]

open Classical in
/-- The affine point count is `q + ∑ χ(f(x))`. -/
theorem hyperellipticAffinePoints_card {F : Type*}
    [Field F] [Fintype F] (hF : ringChar F ≠ 2) (f : F[X]) :
    ((hyperellipticAffinePointFinset f).card : ℤ) =
      (Fintype.card F : ℤ) + ∑ x : F, quadraticChar F (f.eval x) := by
  classical
  rw [hyperellipticAffinePointFinset_card_fiber]
  push_cast
  have hsqrt (x : F) :
      ((Finset.univ.filter fun y : F => y ^ 2 = f.eval x).card : ℤ) =
        quadraticChar F (f.eval x) + 1 := by
    simpa only [Set.toFinset_ofPred] using
      quadraticChar_card_sqrts hF (f.eval x)
  simp_rw [hsqrt]
  simp [Finset.sum_add_distrib, add_comm]

/-- Inputs on which the quadratic character has the specified integer value. -/
noncomputable def quadraticValueFinset {F : Type*}
    [Field F] [Fintype F] (f : F[X]) (a : ℤ) : Finset F := by
  classical
  exact Finset.univ.filter fun x => quadraticChar F (f.eval x) = a

open Classical in
/-- A quadratic-character sum is the number of square inputs minus the number
of nonsquare inputs. -/
theorem sum_quadraticChar_eq_card_one_sub_card_neg_one
    {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    ∑ x : F, quadraticChar F (f.eval x) =
      (quadraticValueFinset f 1).card -
        (quadraticValueFinset f (-1)).card := by
  classical
  calc
    ∑ x : F, quadraticChar F (f.eval x) =
        ∑ x : F, (
          (if quadraticChar F (f.eval x) = 1 then (1 : ℤ) else 0) -
            (if quadraticChar F (f.eval x) = -1 then (1 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro x _hx
      rcases quadraticChar_isQuadratic F (f.eval x) with hzero | hsquare
      · simp [hzero]
      · rcases hsquare with hone | hneg
        · simp [hone]
        · simp [hneg]
    _ = (quadraticValueFinset f 1).card -
        (quadraticValueFinset f (-1)).card := by
      have hind (a : ℤ) :
          (∑ x : F, if quadraticChar F (f.eval x) = a then (1 : ℤ) else 0) =
            ((quadraticValueFinset f a).card : ℤ) := by
        simpa only [quadraticValueFinset] using
          (Finset.sum_boole (R := ℤ)
            (fun x : F => quadraticChar F (f.eval x) = a) Finset.univ)
      rw [Finset.sum_sub_distrib, hind 1, hind (-1)]

/-- Exact square-versus-nonsquare form of the affine point-count defect,
equation (12) in the Stepanov proof. -/
theorem hyperellipticAffinePoint_defect_eq
    {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (f : F[X]) :
    ((hyperellipticAffinePointFinset f).card : ℤ) - Fintype.card F =
      (quadraticValueFinset f 1).card -
        (quadraticValueFinset f (-1)).card := by
  rw [hyperellipticAffinePoints_card hF f,
    sum_quadraticChar_eq_card_one_sub_card_neg_one f]
  ring

/-- Euler's criterion in the exact exponent convention used by the
Stepanov auxiliary polynomial. -/
theorem quadraticChar_eq_one_iff_pow_half
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hqodd : Odd (Fintype.card F)) (z : F) :
    quadraticChar F z = 1 ↔
      z ^ ((Fintype.card F - 1) / 2) = 1 := by
  have hqhalf : Fintype.card F / 2 =
      (Fintype.card F - 1) / 2 := by
    obtain ⟨k, hk⟩ := hqodd
    omega
  rw [← hqhalf]
  by_cases hz : z = 0
  · subst z
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    have he : Fintype.card F / 2 ≠ 0 :=
      (Nat.div_pos hcard (by omega)).ne'
    simp [zero_pow he]
  · rw [quadraticChar_eq_pow_of_char_ne_two hF hz]
    by_cases hp : z ^ (Fintype.card F / 2) = 1
    · simp [hp]
    · simp [hp]

/-- The nonsquare half of Euler's criterion in the Stepanov exponent
convention. -/
theorem quadraticChar_eq_neg_one_iff_pow_half
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hqodd : Odd (Fintype.card F)) (z : F) :
    quadraticChar F z = -1 ↔
      z ^ ((Fintype.card F - 1) / 2) = -1 := by
  have hqhalf : Fintype.card F / 2 =
      (Fintype.card F - 1) / 2 := by
    obtain ⟨k, hk⟩ := hqodd
    omega
  rw [← hqhalf]
  by_cases hz : z = 0
  · subst z
    have hcard : 1 < Fintype.card F := Fintype.one_lt_card
    have he : Fintype.card F / 2 ≠ 0 :=
      (Nat.div_pos hcard (by omega)).ne'
    simp [zero_pow he]
  · rw [quadraticChar_eq_pow_of_char_ne_two hF hz]
    have hone : (1 : F) ≠ -1 :=
      (Ring.neg_one_ne_one_of_char_ne_two hF).symm
    by_cases hp : z ^ (Fintype.card F / 2) = 1
    · simp [hp, hone]
    · have hn := Or.resolve_left (FiniteField.pow_dichotomy hF hz) hp
      simp [hn, Ring.neg_one_ne_one_of_char_ne_two hF]

/-- The union of the zero-character fiber and one prescribed character
fiber, denoted `N₀ + Nₐ` in the source. -/
noncomputable def quadraticZeroOrValueFinset {F : Type*}
    [Field F] [Fintype F] (f : F[X]) (a : ℤ) : Finset F := by
  classical
  exact Finset.univ.filter fun x =>
    quadraticChar F (f.eval x) = 0 ∨ quadraticChar F (f.eval x) = a

/-- The same source fiber in the power-value convention consumed by the
Stepanov auxiliary polynomial. -/
noncomputable def stepanovValueFinset {F : Type*}
    [Field F] [Fintype F] (f : F[X]) (a : F) : Finset F := by
  classical
  exact Finset.univ.filter fun x =>
    f.eval x = 0 ∨ (f.eval x) ^ ((Fintype.card F - 1) / 2) = a

/-- The exact disjoint-cardinality decomposition `#(N₀ ∪ Nₐ)=N₀+Nₐ`. -/
theorem quadraticZeroOrValueFinset_card
    {F : Type*} [Field F] [Fintype F]
    (f : F[X]) {a : ℤ} (ha : a ≠ 0) :
    (quadraticZeroOrValueFinset f a).card =
      (quadraticValueFinset f 0).card +
        (quadraticValueFinset f a).card := by
  classical
  have hunion : quadraticZeroOrValueFinset f a =
      quadraticValueFinset f 0 ∪ quadraticValueFinset f a := by
    ext x
    simp only [quadraticZeroOrValueFinset, quadraticValueFinset,
      Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
  rw [hunion, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  · intro x hx0 hxa
    simp only [quadraticValueFinset, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx0 hxa
    exact ha (hxa.symm.trans hx0)

/-- Euler's criterion identifies the source `N₀+N₁` fiber with the
power-value set used in equation (14). -/
theorem quadraticZeroOrOne_eq_stepanovValueFinset
    {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (hqodd : Odd (Fintype.card F)) (f : F[X]) :
    quadraticZeroOrValueFinset f 1 = stepanovValueFinset f 1 := by
  classical
  ext x
  simp only [quadraticZeroOrValueFinset, stepanovValueFinset,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [quadraticChar_eq_zero_iff]
  exact or_congr Iff.rfl (quadraticChar_eq_one_iff_pow_half hF hqodd _)

/-- The analogous Euler-criterion bridge for the `N₀+N₋₁` fiber. -/
theorem quadraticZeroOrNegOne_eq_stepanovValueFinset
    {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (hqodd : Odd (Fintype.card F)) (f : F[X]) :
    quadraticZeroOrValueFinset f (-1) = stepanovValueFinset f (-1) := by
  classical
  ext x
  simp only [quadraticZeroOrValueFinset, stepanovValueFinset,
    Finset.mem_filter, Finset.mem_univ, true_and]
  rw [quadraticChar_eq_zero_iff]
  exact or_congr Iff.rfl
    (quadraticChar_eq_neg_one_iff_pow_half hF hqodd _)

/-- The three quadratic-character fibers partition the finite field. -/
theorem quadraticValueFinset_card_partition
    {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    (quadraticValueFinset f 0).card +
      (quadraticValueFinset f 1).card +
        (quadraticValueFinset f (-1)).card = Fintype.card F := by
  classical
  let S0 := quadraticValueFinset f 0
  let S1 := quadraticValueFinset f 1
  let Sm := quadraticValueFinset f (-1)
  have h01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [S0, S1, quadraticValueFinset, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx0 hx1
    omega
  have h01m : Disjoint (S0 ∪ S1) Sm := by
    rw [Finset.disjoint_left]
    intro x hx01 hxm
    simp only [Finset.mem_union] at hx01
    simp only [S0, S1, Sm, quadraticValueFinset, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx01 hxm
    rcases hx01 with hx0 | hx1 <;> omega
  have hall : S0 ∪ S1 ∪ Sm = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases quadraticChar_isQuadratic F (f.eval x) with h0 | hpm
    · left
      left
      simpa [S0, quadraticValueFinset] using h0
    · rcases hpm with h1 | hm
      · left
        right
        simpa [S1, quadraticValueFinset] using h1
      · right
        simpa [Sm, quadraticValueFinset] using hm
  rw [← Finset.card_univ, ← hall, Finset.card_union_of_disjoint h01m,
    Finset.card_union_of_disjoint h01]

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.Algebra =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Hasse derivatives and multiplicities

Proves the Hasse-derivative root criterion, multiplicity bounds, and degree control
for auxiliary-polynomial derivatives. Reference: Harcos (2015), §4, equations
(14)–(15) and Lemmas 8–10; Stepanov (1972).
-/

open scoped BigOperators

namespace KloostermanWeil.Stepanov

open Polynomial

/-- A point has multiplicity at least `l` exactly when its first `l` Hasse
derivatives vanish.  This is Stepanov's Hasse-derivative criterion. -/
theorem hasseRootMultiplicityCriterion {F : Type*} [Field F]
    (h : F[X]) (x : F) (l : ℕ) :
    (X - C x) ^ l ∣ h ↔
      ∀ k < l, (hasseDeriv k h).eval x = 0 := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  constructor
  · intro hd k hk
    have := hd k hk
    simpa only [← taylor_apply, taylor_coeff] using this
  · intro hd k hk
    simpa only [← taylor_apply, taylor_coeff] using hd k hk

/-- If every point in `S` is a root of multiplicity at least `l` of a
nonzero polynomial, then `l * #S` is at most its degree.  This is the exact
counting step in Stepanov inequality (14). -/
theorem card_mul_le_natDegree_of_uniform_rootMultiplicity
    {F : Type*} [Field F] (h : F[X]) (hh : h ≠ 0)
    (S : Finset F) {l : ℕ} (hl : 0 < l)
    (hS : ∀ x ∈ S, (X - C x) ^ l ∣ h) :
    l * S.card ≤ h.natDegree := by
  classical
  have hmult : ∀ x ∈ S, l ≤ h.roots.count x := by
    intro x hx
    rw [count_roots]
    exact (le_rootMultiplicity_iff hh).2 (hS x hx)
  have hsubset : S ⊆ h.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset]
    rw [← Multiset.count_pos]
    exact hl.trans_le (hmult x hx)
  calc
    l * S.card = ∑ _x ∈ S, l := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ S, h.roots.count x := by
      exact Finset.sum_le_sum fun x hx => hmult x hx
    _ ≤ ∑ x ∈ h.roots.toFinset, h.roots.count x := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by omega)
    _ = h.roots.card := Multiset.toFinset_sum_count_eq h.roots
    _ ≤ h.natDegree := card_roots' h

/-- The `k`th Hasse derivative of `g * f^n` retains at least `n-k`
factors of `f`.  This is the divisibility part of Stepanov's Lemma 10. -/
theorem pow_sub_dvd_hasseDeriv_mul_pow {F : Type*} [Field F]
    (f g : F[X]) {n k : ℕ} (hk : k ≤ n) :
    f ^ (n - k) ∣ hasseDeriv k (g * f ^ n) := by
  induction n generalizing k g with
  | zero =>
      have hk0 : k = 0 := by omega
      subst k
      simp
  | succ n ih =>
      rw [show g * f ^ (n + 1) = (g * f ^ n) * f by ring]
      rw [hasseDeriv_mul]
      apply Finset.dvd_sum
      intro ij hij
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      by_cases hi : ij.1 ≤ n
      · obtain ⟨u, hu⟩ := ih (g := g) hi
        rw [hu]
        by_cases hj : ij.2 = 0
        · simp only [hj, add_zero] at *
          simp only [hasseDeriv_zero']
          have hsub : n + 1 - ij.1 = (n - ij.1) + 1 := by omega
          rw [← hij]
          rw [hsub, pow_succ]
          refine ⟨u, ?_⟩
          ring
        · have hjpos : 0 < ij.2 := Nat.pos_of_ne_zero hj
          have hle : n + 1 - k ≤ n - ij.1 := by omega
          exact dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (pow_dvd_pow f hle) u)
            (hasseDeriv ij.2 f)
      · have hi' : ij.1 = n + 1 := by omega
        have hk' : k = n + 1 := by omega
        simp [hk']

/-- Cancellation-safe form of the degree conclusion in Stepanov's Lemma 10.
The displayed inequality is equivalent to
`deg u ≤ deg g + k * deg f - k`. -/
theorem hasseDeriv_mul_pow_factor_degree {F : Type*} [Field F]
    (f g : F[X]) (hf : f ≠ 0) (hfdeg : 0 < f.natDegree)
    {n k : ℕ} (hk : k ≤ n) :
    ∃ u : F[X],
      hasseDeriv k (g * f ^ n) = f ^ (n - k) * u ∧
        u.natDegree + k ≤ g.natDegree + k * f.natDegree := by
  by_cases hD : hasseDeriv k (g * f ^ n) = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [hD]
      simp
    simp only [natDegree_zero, zero_add]
    nlinarith
  · obtain ⟨u, hu⟩ := pow_sub_dvd_hasseDeriv_mul_pow f g hk
    have hu0 : u ≠ 0 := by
      intro hu0
      apply hD
      rw [hu, hu0, mul_zero]
    have hg0 : g ≠ 0 := by
      intro hg0
      apply hD
      simp [hg0]
    have hsource : k ≤ (g * f ^ n).natDegree := by
      by_contra hkn
      have hlt : (g * f ^ n).natDegree < k := Nat.lt_of_not_ge hkn
      exact hD (hasseDeriv_eq_zero_of_lt_natDegree _ _ hlt)
    have hdegree0 := natDegree_hasseDeriv_le (g * f ^ n) k
    have hdegree : (hasseDeriv k (g * f ^ n)).natDegree + k ≤
        (g * f ^ n).natDegree := by omega
    rw [hu, natDegree_mul (pow_ne_zero _ hf) hu0, natDegree_pow,
      natDegree_mul hg0 (pow_ne_zero _ hf), natDegree_pow] at hdegree
    have hn : n = (n - k) + k := by omega
    have hnmul : n * f.natDegree =
        (n - k) * f.natDegree + k * f.natDegree := by
      exact (congrArg (fun a : ℕ => a * f.natDegree) hn).trans
        (Nat.add_mul (n - k) k f.natDegree)
    rw [hnmul] at hdegree
    refine ⟨u, hu, ?_⟩
    omega

/-- Canonical quotient after removing the guaranteed factor `f^(n-k)` from
the Hasse derivative. -/
noncomputable def hassePowerQuotient {F : Type*} [Field F]
    (f : F[X]) {n k : ℕ} (hk : k ≤ n) (g : F[X]) : F[X] :=
  Classical.choose (pow_sub_dvd_hasseDeriv_mul_pow f g hk)

/-- Exact factorization defining `hassePowerQuotient`. -/
theorem hassePowerQuotient_spec {F : Type*} [Field F]
    (f : F[X]) {n k : ℕ} (hk : k ≤ n) (g : F[X]) :
    hasseDeriv k (g * f ^ n) =
      f ^ (n - k) * hassePowerQuotient f hk g :=
  Classical.choose_spec (pow_sub_dvd_hasseDeriv_mul_pow f g hk)

/-- For fixed `f`, `n`, and `k`, the quotient in Stepanov's Lemma 10 depends
linearly on `g`. -/
noncomputable def hassePowerQuotientLinearMap {F : Type*} [Field F]
    (f : F[X]) (hf : f ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    F[X] →ₗ[F] F[X] where
  toFun := hassePowerQuotient f hk
  map_add' g h := by
    apply mul_left_cancel₀ (pow_ne_zero (n - k) hf)
    rw [← hassePowerQuotient_spec f hk]
    rw [show (g + h) * f ^ n = g * f ^ n + h * f ^ n by ring]
    rw [map_add]
    rw [hassePowerQuotient_spec f hk,
      hassePowerQuotient_spec f hk]
    ring
  map_smul' c g := by
    apply mul_left_cancel₀ (pow_ne_zero (n - k) hf)
    rw [← hassePowerQuotient_spec f hk]
    rw [show (c • g) * f ^ n = c • (g * f ^ n) by
      simp [smul_eq_C_mul]
      ring]
    rw [map_smul]
    rw [hassePowerQuotient_spec f hk]
    simp only [smul_eq_C_mul]
    rw [RingHom.id_apply]
    ring

/-- Degree bound for the canonical quotient, in the cancellation-safe form
of Stepanov's inequality (16). -/
theorem hassePowerQuotient_natDegree {F : Type*} [Field F]
    (f g : F[X]) (hf : f ≠ 0) (hfdeg : 0 < f.natDegree)
    {n k : ℕ} (hk : k ≤ n) :
    (hassePowerQuotient f hk g).natDegree + k ≤
      g.natDegree + k * f.natDegree := by
  obtain ⟨u, hu, hdeg⟩ := hasseDeriv_mul_pow_factor_degree f g hf hfdeg hk
  have heq : hassePowerQuotient f hk g = u := by
    apply mul_left_cancel₀ (pow_ne_zero (n - k) hf)
    rw [← hassePowerQuotient_spec f hk, ← hu]
  simpa only [heq] using hdeg

/-- Lucas-theorem divisibility needed to show that the `k`th Hasse
derivative does not see an `X^(j*q)` block when `q` is a prime power and
`0 < k < q`. -/
theorem prime_dvd_choose_mul_prime_pow
    {p : ℕ} (hp : p.Prime) (n j k : ℕ)
    (hk0 : 0 < k) (hk : k < p ^ n) :
    p ∣ (j * p ^ n).choose k := by
  induction n generalizing j k with
  | zero => simp at hk; omega
  | succ n ih =>
      let : Fact p.Prime := ⟨hp⟩
      have hp0 : 0 < p := hp.pos
      have hmod := @Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (j * p ^ (n + 1)) k p inferInstance
      have hNmod : j * p ^ (n + 1) % p = 0 := by
        apply Nat.dvd_iff_mod_eq_zero.mp
        rw [pow_succ]
        simpa [mul_assoc] using dvd_mul_left p (j * p ^ n)
      rw [hNmod] at hmod
      by_cases hkmod : k % p = 0
      · have hpk : p ∣ k := Nat.dvd_of_mod_eq_zero hkmod
        have hkdiv0 : 0 < k / p :=
          Nat.div_pos (Nat.le_of_dvd hk0 hpk) hp0
        have hkdiv : k / p < p ^ n := by
          apply (Nat.div_lt_iff_lt_mul hp0).2
          simpa [pow_succ] using hk
        have hNdiv : j * p ^ (n + 1) / p = j * p ^ n := by
          calc
            j * p ^ (n + 1) / p = (j * p ^ n) * p / p := by
              simp only [pow_succ, mul_assoc]
            _ = j * p ^ n := by
              rw [mul_comm]
              exact Nat.mul_div_cancel_left _ hp0
        have hd := ih (j := j) (k := k / p) hkdiv0 hkdiv
        rw [hkmod, Nat.choose_zero_right, one_mul, hNdiv] at hmod
        exact Nat.modEq_zero_iff_dvd.mp
          (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hd))
      · have hkmodpos : 0 < k % p := Nat.pos_of_ne_zero hkmod
        have hchoose : (0 : ℕ).choose (k % p) = 0 :=
          Nat.choose_eq_zero_of_lt hkmodpos
        rw [hchoose, zero_mul] at hmod
        exact Nat.modEq_zero_iff_dvd.mp hmod

/-- A positive Hasse derivative below `q=p^n` annihilates every Frobenius
block `X^(j*q)`. -/
theorem hasseDeriv_X_mul_prime_pow_eq_zero
    {F : Type*} [Field F] {p n j k : ℕ}
    [Fact p.Prime] [CharP F p] (hk0 : 0 < k) (hk : k < p ^ n) :
    hasseDeriv k (X ^ (j * p ^ n) : F[X]) = 0 := by
  rw [X_pow_eq_monomial, hasseDeriv_monomial]
  have hdvd : p ∣ (j * p ^ n).choose k :=
    prime_dvd_choose_mul_prime_pow Fact.out n j k hk0 hk
  have hcast : ((j * p ^ n).choose k : F) = 0 :=
    (CharP.cast_eq_zero_iff F p _).2 hdvd
  rw [hcast, zero_mul, monomial_zero_right]

/-- Below the prime-power block size, Hasse differentiation acts only on
the coefficient polynomial in `g * X^(j*q)`.  This is the exact identity
used to pass from equation (18) to equation (20). -/
theorem hasseDeriv_mul_X_mul_prime_pow
    {F : Type*} [Field F] {p n j k : ℕ}
    [Fact p.Prime] [CharP F p] (hk : k < p ^ n) (g : F[X]) :
    hasseDeriv k (g * X ^ (j * p ^ n)) =
      hasseDeriv k g * X ^ (j * p ^ n) := by
  rw [hasseDeriv_mul]
  rw [Finset.sum_eq_single (k, 0)]
  · simp
  · intro a ha hane
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
    by_cases ha2 : a.2 = 0
    · exfalso
      apply hane
      ext <;> omega
    · have ha2pos : 0 < a.2 := Nat.pos_of_ne_zero ha2
      have ha2lt : a.2 < p ^ n := by omega
      rw [hasseDeriv_X_mul_prime_pow_eq_zero ha2pos ha2lt, mul_zero]
  · simp

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.Auxiliary =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Auxiliary-polynomial coefficient space

Constructs the coefficient space and base-`q` encoding of Harcos (2015), §5, equations
(18)–(22). The variable-versus-equation count yields a nonzero solution, and the
degree decomposition prevents cancellation; see also Stepanov (1972).
-/

open scoped BigOperators

namespace KloostermanWeil.Stepanov

open Module Polynomial

/-- A polynomial is a square after extension to an algebraic closure
exactly when it is a nonzero scalar times a square over the ground field.
This predicate is the form needed in Stepanov's
nonvanishing argument. -/
def IsScalarSquare {F : Type*} [Field F] (f : F[X]) : Prop :=
  ∃ c : F, c ≠ 0 ∧ ∃ g : F[X], f = C c * g ^ 2

/-- UFD cancellation used in the auxiliary-polynomial nonvanishing proof. -/
theorem isScalarSquare_of_sq_mul_eq_sq_mul_C
    {F : Type*} [Field F] {f r s : F[X]} {c : F}
    (hc : c ≠ 0) (hr : r ≠ 0)
    (heq : r ^ 2 * f = s ^ 2 * C c) :
    IsScalarSquare f := by
  have hu : IsUnit (C c : F[X]) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hd0 : r ^ 2 ∣ s ^ 2 * C c := ⟨f, heq.symm⟩
  have hd : r ^ 2 ∣ s ^ 2 := (hu.dvd_mul_right).mp hd0
  have hrs : r ∣ s :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (R := F[X]) (n := 2) (by norm_num)).mp hd
  obtain ⟨t, rfl⟩ := hrs
  refine ⟨c, hc, t, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  calc
    r ^ 2 * f = (r * t) ^ 2 * C c := heq
    _ = r ^ 2 * (C c * t ^ 2) := by ring

/-- The pairs of coefficient families `(r_j,s_j)` in Stepanov equation
(18), with every polynomial of degree strictly less than `d`. -/
abbrev StepanovCoefficientSpace (F : Type*) [Field F]
    (J d : ℕ) :=
  (Fin J → Polynomial.degreeLT F d) ×
    (Fin J → Polynomial.degreeLT F d)

/-- Exact number `2 J d` of scalar variables in the auxiliary-polynomial
coefficient space. -/
theorem finrank_stepanovCoefficientSpace {F : Type*} [Field F]
    (J d : ℕ) :
    finrank F (StepanovCoefficientSpace F J d) = 2 * J * d := by
  rw [Module.finrank_prod]
  simp only [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F d),
    Module.finrank_pi_fintype, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ]
  simp
  ring

/-- Exact number `l E` of scalar equations in an `l`-tuple of polynomial
constraints of degree below `E`. -/
theorem finrank_stepanovConstraintSpace {F : Type*} [Field F]
    (l E : ℕ) :
    finrank F (Fin l → Polynomial.degreeLT F E) = l * E := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis F E),
    Fintype.card_fin, Finset.sum_const, Finset.card_univ]
  simp

/-- A homogeneous finite-dimensional linear system with fewer equations
than variables has a nonzero solution. -/
theorem exists_ne_zero_solution_of_finrank_lt
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    [FiniteDimensional F V] [FiniteDimensional F W]
    (L : V →ₗ[F] W) (h : finrank F W < finrank F V) :
    ∃ v : V, v ≠ 0 ∧ L v = 0 := by
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h
  rw [Submodule.ne_bot_iff] at hk
  obtain ⟨v, hv, hv0⟩ := hk
  exact ⟨v, hv0, hv⟩

/-- A base-`q` sum of polynomial blocks of degree below `q` has a unique
block expansion.  This is the exact algebra behind the first congruence in
the nonvanishing argument following equation (19). -/
theorem polynomial_block_sum_eq_zero_iff
    {F : Type*} [Field F] (P : ℕ → F[X]) (J q : ℕ)
    (hdeg : ∀ j < J, (P j).natDegree < q) :
    (∑ j ∈ Finset.range J, P j * X ^ (j * q) = 0) ↔
      ∀ j < J, P j = 0 := by
  constructor
  · intro hsum j hj
    ext n
    have hn : q ≤ n → (P j).coeff n = 0 := by
      intro hqn
      exact coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le (hdeg j hj) hqn)
    by_cases hnq : n < q
    · have hc := congrArg (Polynomial.lcoeff F (n + j * q)) hsum
      simp only [map_sum, Polynomial.lcoeff_apply, coeff_zero] at hc
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj)] at hc
      · simpa [coeff_mul_X_pow', Nat.le_add_left,
          Nat.add_sub_cancel_right] using hc
      · intro i hi hij
        simp only [Finset.mem_range] at hi
        by_cases hijlt : i < j
        · rw [coeff_mul_X_pow', if_pos]
          · apply coeff_eq_zero_of_natDegree_lt
            have hmul : (i + 1) * q ≤ j * q :=
              Nat.mul_le_mul_right q (Nat.succ_le_iff.2 hijlt)
            have hadd : q + i * q ≤ n + j * q := by
              calc
                q + i * q = (i + 1) * q := by ring
                _ ≤ j * q := hmul
                _ ≤ n + j * q := Nat.le_add_left _ _
            have hdiff : q ≤ n + j * q - i * q :=
              Nat.le_sub_of_add_le hadd
            exact (hdeg i hi).trans_le hdiff
          · have hmul : i * q ≤ j * q :=
              Nat.mul_le_mul_right q (Nat.le_of_lt hijlt)
            exact hmul.trans (Nat.le_add_left _ _)
        · rw [coeff_mul_X_pow', if_neg]
          have hji : j < i :=
            lt_of_le_of_ne (Nat.le_of_not_gt hijlt) hij.symm
          have hmul : (j + 1) * q ≤ i * q :=
            Nat.mul_le_mul_right q (Nat.succ_le_iff.2 hji)
          have hlt : n + j * q < i * q := by
            calc
              n + j * q < q + j * q := Nat.add_lt_add_right hnq _
              _ = (j + 1) * q := by ring
              _ ≤ i * q := hmul
          exact Nat.not_le_of_lt hlt
    · exact hn (Nat.le_of_not_gt hnq)
  · intro hzero
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero j (Finset.mem_range.1 hj), zero_mul]

/-- In a finite base-`q` block sum, if all earlier blocks vanish, the
first remaining block is divisible by `X^q`. -/
theorem X_pow_dvd_first_fin_polynomial_block
    {F : Type*} [Field F]
    {J q : ℕ} (P : Fin J → F[X]) (i : Fin J)
    (hprev : ∀ j : Fin J, (j : ℕ) < i → P j = 0)
    (hsum : ∑ j : Fin J, P j * X ^ ((j : ℕ) * q) = 0) :
    X ^ q ∣ P i := by
  rw [X_pow_dvd_iff]
  intro n hn
  have hc := congrArg (Polynomial.lcoeff F (n + (i : ℕ) * q)) hsum
  simp only [map_sum, Polynomial.lcoeff_apply, coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa [coeff_mul_X_pow', Nat.le_add_left,
      Nat.add_sub_cancel_right] using hc
  · intro j _hj hji
    by_cases hji_lt : (j : ℕ) < i
    · rw [hprev j hji_lt, zero_mul, coeff_zero]
    · rw [coeff_mul_X_pow', if_neg]
      have hij : (i : ℕ) < j := lt_of_le_of_ne
        (Nat.le_of_not_gt hji_lt) (fun h ↦ hji (Fin.ext h.symm))
      have hmul : ((i : ℕ) + 1) * q ≤ (j : ℕ) * q :=
        Nat.mul_le_mul_right q (Nat.succ_le_iff.2 hij)
      have hlt : n + (i : ℕ) * q < (j : ℕ) * q := by
        calc
          n + (i : ℕ) * q < q + (i : ℕ) * q :=
            Nat.add_lt_add_right hn _
          _ = ((i : ℕ) + 1) * q := by ring
          _ ≤ (j : ℕ) * q := hmul
      exact Nat.not_le_of_lt hlt
  · simp

/-- If every earlier block vanishes and a base-`q` block sum is zero, its
first remaining block is divisible by `X^q`.  Unlike block uniqueness, this
statement requires no degree bound and is the congruence actually used in
the source nonvanishing argument after equation (19). -/
theorem X_pow_dvd_first_nonzero_polynomial_block
    {F : Type*} [Field F] (P : ℕ → F[X]) (J q i : ℕ)
    (hi : i < J) (hprev : ∀ j < i, P j = 0)
    (hsum : ∑ j ∈ Finset.range J, P j * X ^ (j * q) = 0) :
    X ^ q ∣ P i := by
  exact X_pow_dvd_first_fin_polynomial_block
    (fun j : Fin J => P j) ⟨i, hi⟩ (fun j hj => hprev j hj)
    (by simpa only [Finset.sum_range] using hsum)

/-- Over a finite field, `f^q` is congruent to its constant coefficient
modulo `X^q`.  This is the Frobenius congruence used verbatim in the
nonvanishing argument following equation (19). -/
theorem X_card_pow_dvd_pow_card_sub_C_coeff_zero
    {F : Type*} [Field F] [Fintype F] (f : F[X]) :
    X ^ Fintype.card F ∣ f ^ Fintype.card F - C (f.coeff 0) := by
  rw [← FiniteField.expand_card f]
  rw [X_pow_dvd_iff]
  intro n hn
  rw [coeff_sub, coeff_expand (Fintype.card_pos) f]
  by_cases hn0 : n = 0
  · subst n
    simp
  · have hndvd : ¬ Fintype.card F ∣ n := by
      intro hdvd
      exact hn0 (Nat.eq_zero_of_dvd_of_lt hdvd hn)
    rw [if_neg hndvd, zero_sub, coeff_C]
    simp [hn0]

/-- Squaring the first-block congruence and applying finite-field
Frobenius gives the source congruence
`r² f ≡ s² f(0) (mod X^q)`. -/
theorem X_card_pow_dvd_sq_mul_sub_sq_mul_C
    {F : Type*} [Field F] [Fintype F]
    {f r s : F[X]} (hqodd : Odd (Fintype.card F))
    (hd : X ^ Fintype.card F ∣
      r + s * f ^ ((Fintype.card F - 1) / 2)) :
    X ^ Fintype.card F ∣ r ^ 2 * f - s ^ 2 * C (f.coeff 0) := by
  let q := Fintype.card F
  let e := (q - 1) / 2
  have he : 2 * e + 1 = q := by
    rcases hqodd with ⟨t, ht⟩
    dsimp [q, e]
    omega
  have h1 : X ^ q ∣ (r + s * f ^ e) * ((r - s * f ^ e) * f) :=
    dvd_mul_of_dvd_left hd _
  have h1' : X ^ q ∣ r ^ 2 * f - s ^ 2 * f ^ q := by
    convert h1 using 1
    rw [← he]
    ring
  have hfrob := X_card_pow_dvd_pow_card_sub_C_coeff_zero f
  have h2 : X ^ q ∣ s ^ 2 * (f ^ q - C (f.coeff 0)) :=
    dvd_mul_of_dvd_right hfrob _
  have htotal := dvd_add h1' h2
  convert htotal using 1
  ring

/-- A polynomial of degree below `q` divisible by `X^q` is zero. -/
theorem eq_zero_of_X_pow_dvd_of_natDegree_lt
    {F : Type*} [Field F] {P : F[X]} {q : ℕ}
    (hd : X ^ q ∣ P) (hdeg : P.natDegree < q) : P = 0 := by
  obtain ⟨u, rfl⟩ := hd
  by_cases hu : u = 0
  · simp [hu]
  have hx : (X ^ q : F[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  rw [natDegree_mul hx hu, natDegree_X_pow] at hdeg
  omega

/-- Under the source degree restriction, the preceding congruence is an
actual polynomial identity. -/
theorem sq_mul_eq_sq_mul_C_of_X_card_pow_dvd
    {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {d : ℕ} (hd : 0 < d)
    (hsize : 2 * (d - 1) + f.natDegree < Fintype.card F)
    (r s : Polynomial.degreeLT F d)
    (hdiv : X ^ Fintype.card F ∣
      (r : F[X]) ^ 2 * f - (s : F[X]) ^ 2 * C (f.coeff 0)) :
    (r : F[X]) ^ 2 * f = (s : F[X]) ^ 2 * C (f.coeff 0) := by
  have hrdeg : (r : F[X]).natDegree < d := by
    by_cases hr : (r : F[X]) = 0
    · simp [hr, hd]
    · exact (natDegree_lt_iff_degree_lt hr).2 (mem_degreeLT.1 r.2)
  have hsdeg : (s : F[X]).natDegree < d := by
    by_cases hs : (s : F[X]) = 0
    · simp [hs, hd]
    · exact (natDegree_lt_iff_degree_lt hs).2 (mem_degreeLT.1 s.2)
  have hleft : (((r : F[X]) ^ 2 * f).natDegree) < Fintype.card F := by
    calc
      _ ≤ 2 * (r : F[X]).natDegree + f.natDegree := by
        exact natDegree_mul_le.trans
          (Nat.add_le_add_right
            (natDegree_pow_le : ((r : F[X]) ^ 2).natDegree ≤
              2 * (r : F[X]).natDegree) _)
      _ ≤ 2 * (d - 1) + f.natDegree := by omega
      _ < _ := hsize
  have hright : (((s : F[X]) ^ 2 * C (f.coeff 0)).natDegree) <
      Fintype.card F := by
    calc
      _ ≤ 2 * (s : F[X]).natDegree := by
        calc
          _ = (C (f.coeff 0) * (s : F[X]) ^ 2).natDegree := by rw [mul_comm]
          _ ≤ ((s : F[X]) ^ 2).natDegree := natDegree_C_mul_le _ _
          _ ≤ 2 * (s : F[X]).natDegree := by exact natDegree_pow_le
      _ ≤ 2 * (d - 1) := by omega
      _ ≤ 2 * (d - 1) + f.natDegree := Nat.le_add_right _ _
      _ < _ := hsize
  have hdeg : (((r : F[X]) ^ 2 * f -
      (s : F[X]) ^ 2 * C (f.coeff 0)).natDegree) < Fintype.card F :=
    (natDegree_sub_le _ _).trans_lt (max_lt hleft hright)
  have hz : (r : F[X]) ^ 2 * f -
      (s : F[X]) ^ 2 * C (f.coeff 0) = 0 :=
    eq_zero_of_X_pow_dvd_of_natDegree_lt hdiv hdeg
  exact sub_eq_zero.mp hz

/-- One coefficient block in equation (18) is injective modulo `X^q`
under the source nonsquare and degree hypotheses. -/
theorem stepanovCoefficientPair_eq_zero_of_X_card_pow_dvd
    {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {d : ℕ} (hd : 0 < d)
    (hqodd : Odd (Fintype.card F))
    (hsize : 2 * (d - 1) + f.natDegree < Fintype.card F)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f)
    (r s : Polynomial.degreeLT F d)
    (hdiv : X ^ Fintype.card F ∣
      (r : F[X]) + (s : F[X]) *
        f ^ ((Fintype.card F - 1) / 2)) :
    r = 0 ∧ s = 0 := by
  have hcong := X_card_pow_dvd_sq_mul_sub_sq_mul_C hqodd hdiv
  have heq := sq_mul_eq_sq_mul_C_of_X_card_pow_dvd hd hsize r s hcong
  have hr : (r : F[X]) = 0 := by
    by_contra hr
    exact hnsq (isScalarSquare_of_sq_mul_eq_sq_mul_C hf0 hr heq)
  have hs : (s : F[X]) = 0 := by
    rw [hr, zero_pow (by norm_num), zero_mul] at heq
    have hc : (C (f.coeff 0) : F[X]) ≠ 0 := C_ne_zero.mpr hf0
    exact eq_zero_of_pow_eq_zero
      (mul_eq_zero.mp heq.symm |>.resolve_right hc)
  exact ⟨Subtype.ext hr, Subtype.ext hs⟩

/-- The polynomial inside the leading factor `f^l` in Stepanov equation
(18). -/
noncomputable def stepanovAuxiliaryCore
    {F : Type*} [Field F] (f : F[X])
    (q J d : ℕ) (v : StepanovCoefficientSpace F J d) : F[X] :=
  ∑ j : Fin J,
    ((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ ((q - 1) / 2)) *
      X ^ ((j : ℕ) * q)

/-- Stepanov's auxiliary polynomial `h_a`; the sign `a` enters the
homogeneous constraints rather than this defining expression. -/
noncomputable def stepanovAuxiliary
    {F : Type*} [Field F] (f : F[X])
    (q l J d : ℕ) (v : StepanovCoefficientSpace F J d) : F[X] :=
  f ^ l * stepanovAuxiliaryCore f q J d v

/-- Exact equation (18), exposed as a theorem for later source-order
composition. -/
theorem stepanovAuxiliary_equation18
    {F : Type*} [Field F] (f : F[X])
    (q l J d : ℕ) (v : StepanovCoefficientSpace F J d) :
    stepanovAuxiliary f q l J d v =
      f ^ l * ∑ j : Fin J,
        ((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ ((q - 1) / 2)) *
          X ^ ((j : ℕ) * q) := rfl

/-- The nonzero coefficient vector supplied by the homogeneous system
produces a genuinely nonzero auxiliary polynomial.  This completes the
nonvanishing paragraph following equation (19), rather than assuming it. -/
theorem stepanovAuxiliary_ne_zero
    {F : Type*} [Field F] [Fintype F]
    {f : F[X]} {l J d : ℕ} (hf : f ≠ 0) (hd : 0 < d)
    (hqodd : Odd (Fintype.card F))
    (hsize : 2 * (d - 1) + f.natDegree < Fintype.card F)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f)
    (v : StepanovCoefficientSpace F J d) (hv : v ≠ 0) :
    stepanovAuxiliary f (Fintype.card F) l J d v ≠ 0 := by
  intro hzero
  have hcore : stepanovAuxiliaryCore f (Fintype.card F) J d v = 0 := by
    unfold stepanovAuxiliary at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hf)
  have hall : ∀ i : ℕ, (hi : i < J) →
      v.1 ⟨i, hi⟩ = 0 ∧ v.2 ⟨i, hi⟩ = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      let ii : Fin J := ⟨i, hi⟩
      have hprev : ∀ j : Fin J, (j : ℕ) < ii →
          ((v.1 j : F[X]) + (v.2 j : F[X]) *
            f ^ ((Fintype.card F - 1) / 2)) = 0 := by
        intro j hj
        obtain ⟨hr, hs⟩ := ih j hj j.isLt
        rw [hr, hs]
        simp
      have hdiv : X ^ Fintype.card F ∣
          (v.1 ii : F[X]) + (v.2 ii : F[X]) *
            f ^ ((Fintype.card F - 1) / 2) := by
        apply X_pow_dvd_first_fin_polynomial_block
          (fun j : Fin J => (v.1 j : F[X]) + (v.2 j : F[X]) *
            f ^ ((Fintype.card F - 1) / 2)) ii hprev
        exact hcore
      exact stepanovCoefficientPair_eq_zero_of_X_card_pow_dvd
        hd hqodd hsize hf0 hnsq (v.1 ii) (v.2 ii) hdiv
  apply hv
  apply Prod.ext
  · funext i
    exact (hall i i.isLt).1
  · funext i
    exact (hall i i.isLt).2

/-- Exact Hasse-derivative factorization (20) for the auxiliary polynomial.
The two quotient families are the source polynomials `r_j^(k)` and
`s_j^(k)` from Lemma 10. -/
theorem stepanovAuxiliary_equation20
    {F : Type*} [Field F] {p n l J d k : ℕ}
    [Fact p.Prime] [CharP F p]
    (f : F[X]) (v : StepanovCoefficientSpace F J d)
    (hk : k ≤ l) (hkq : k < p ^ n) :
    hasseDeriv k (stepanovAuxiliary f (p ^ n) l J d v) =
      f ^ (l - k) * ∑ j : Fin J,
        (hassePowerQuotient f hk (v.1 j) +
          hassePowerQuotient f
            (show k ≤ l + ((p ^ n - 1) / 2) by omega) (v.2 j) *
              f ^ ((p ^ n - 1) / 2)) *
          X ^ ((j : ℕ) * (p ^ n)) := by
  let e := (p ^ n - 1) / 2
  have hkle : k ≤ l + e := by omega
  have hsource : stepanovAuxiliary f (p ^ n) l J d v =
      ∑ j : Fin J,
        ((v.1 j : F[X]) * f ^ l + (v.2 j : F[X]) * f ^ (l + e)) *
          X ^ ((j : ℕ) * (p ^ n)) := by
    rw [stepanovAuxiliary_equation18]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    dsimp [e]
    ring
  rw [hsource, map_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [hasseDeriv_mul_X_mul_prime_pow hkq]
  rw [map_add]
  rw [hassePowerQuotient_spec f hk]
  rw [hassePowerQuotient_spec f hkle]
  have hexp : l + e - k = (l - k) + e := by omega
  rw [hexp, pow_add]
  dsimp [e]
  ring

/-- Source-sharp cancellation-safe form of equation (21).  Moving `k` to
the right recovers `deg g^(k) < d + k (deg f - 1)` without truncated
subtraction in the Lean statement. -/
theorem stepanovQuotient_equation21
    {F : Type*} [Field F] (f : F[X])
    (hf : f ≠ 0) (hfdeg : 0 < f.natDegree)
    {d N k : ℕ} (hd : 0 < d) (hk : k ≤ N)
    (g : Polynomial.degreeLT F d) :
    (hassePowerQuotient f hk g).natDegree + k <
      d + k * f.natDegree := by
  have hgdeg : (g : F[X]).natDegree < d := by
    by_cases hg : (g : F[X]) = 0
    · rw [hg, natDegree_zero]
      exact hd
    · exact (natDegree_lt_iff_degree_lt hg).2
        (Polynomial.mem_degreeLT.1 g.2)
  exact (hassePowerQuotient_natDegree f g hf hfdeg hk).trans_lt
    (Nat.add_lt_add_right hgdeg _)

/-- The `k`th homogeneous polynomial constraint in equation (22). -/
noncomputable def stepanovConstraintPolynomial
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (q l J d k : ℕ) (hk : k ≤ l)
    (v : StepanovCoefficientSpace F J d) : F[X] :=
  ∑ j : Fin J,
    (hassePowerQuotient f hk (v.1 j) +
      C a * hassePowerQuotient f
        (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)) *
      X ^ (j : ℕ)

/-- Exact degree count behind equations (21)--(22). -/
theorem stepanovConstraintPolynomial_natDegree
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (hf : f ≠ 0) (hm : 0 < f.natDegree)
    {q l J d k : ℕ} (hd : 0 < d) (hk : k ≤ l)
    (v : StepanovCoefficientSpace F J d) :
    (stepanovConstraintPolynomial f a q l J d k hk v).natDegree <
      d + k * (f.natDegree - 1) + J := by
  have hbase : d + k * (f.natDegree - 1) + k =
      d + k * f.natDegree := by
    have hm' : f.natDegree - 1 + 1 = f.natDegree := by omega
    calc
      d + k * (f.natDegree - 1) + k =
          d + (k * (f.natDegree - 1) + k * 1) := by omega
      _ = d + k * ((f.natDegree - 1) + 1) := by rw [Nat.mul_add]
      _ = d + k * f.natDegree := by rw [hm']
  unfold stepanovConstraintPolynomial
  have hsum : (∑ j : Fin J,
      (hassePowerQuotient f hk (v.1 j) +
        C a * hassePowerQuotient f
          (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)) * X ^ (j : ℕ)).natDegree ≤
      d + k * (f.natDegree - 1) + J - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _hj
    have hr := stepanovQuotient_equation21 f hf hm hd hk (v.1 j)
    have hs := stepanovQuotient_equation21 f hf hm hd
      (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)
    have hr' : (hassePowerQuotient f hk (v.1 j)).natDegree <
        d + k * (f.natDegree - 1) := by omega
    have hs' : (hassePowerQuotient f
        (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)).natDegree <
        d + k * (f.natDegree - 1) := by omega
    have hterm : ((hassePowerQuotient f hk (v.1 j) +
        C a * hassePowerQuotient f
          (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)) *
        X ^ (j : ℕ)).natDegree < d + k * (f.natDegree - 1) + J := by
      calc
        _ ≤ max (hassePowerQuotient f hk (v.1 j)).natDegree
            (C a * hassePowerQuotient f
              (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)).natDegree + j := by
          exact natDegree_mul_le.trans
            (add_le_add (natDegree_add_le _ _) (by simp))
        _ < d + k * (f.natDegree - 1) + J := by
          have hca : (C a * hassePowerQuotient f
              (show k ≤ l + ((q - 1) / 2) by omega) (v.2 j)).natDegree <
              d + k * (f.natDegree - 1) :=
            (natDegree_C_mul_le _ _).trans_lt hs'
          exact Nat.add_lt_add (max_lt hr' hca) j.isLt
    exact Nat.le_pred_of_lt hterm
  exact hsum.trans_lt (by omega)

/-- The complete homogeneous linear system (22), with each row placed in
its source-sharp degree-bounded polynomial space. -/
noncomputable def stepanovConstraintLinearMap
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (q l J d : ℕ) (hd : 0 < d) :
    StepanovCoefficientSpace F J d →ₗ[F]
      ((k : Fin l) → Polynomial.degreeLT F
        (d + (k : ℕ) * (f.natDegree - 1) + J)) where
  toFun v k := ⟨stepanovConstraintPolynomial f a q l J d k k.isLt.le v, by
    rw [Polynomial.mem_degreeLT]
    by_cases hz : stepanovConstraintPolynomial f a q l J d k k.isLt.le v = 0
    · rw [hz, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hz, Nat.cast_lt]
      exact stepanovConstraintPolynomial_natDegree
        f a hf hm hd k.isLt.le v⟩
  map_add' v w := by
    apply _root_.funext
    intro k
    apply Subtype.ext
    change stepanovConstraintPolynomial f a q l J d k k.isLt.le (v + w) =
      stepanovConstraintPolynomial f a q l J d k k.isLt.le v +
        stepanovConstraintPolynomial f a q l J d k k.isLt.le w
    unfold stepanovConstraintPolynomial
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _hj
    have hr : hassePowerQuotient f k.isLt.le ((v + w).1 j) =
        hassePowerQuotient f k.isLt.le (v.1 j) +
          hassePowerQuotient f k.isLt.le (w.1 j) := by
      change hassePowerQuotient f k.isLt.le (v.1 j + w.1 j) = _
      exact (hassePowerQuotientLinearMap f hf k.isLt.le).map_add _ _
    have hs : hassePowerQuotient f
          (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) ((v + w).2 j) =
        hassePowerQuotient f
            (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) (v.2 j) +
          hassePowerQuotient f
            (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) (w.2 j) := by
      change hassePowerQuotient f _ (v.2 j + w.2 j) = _
      exact (hassePowerQuotientLinearMap f hf
        (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega)).map_add _ _
    rw [hr, hs]
    ring
  map_smul' c v := by
    apply _root_.funext
    intro k
    apply Subtype.ext
    change stepanovConstraintPolynomial f a q l J d k k.isLt.le (c • v) =
      c • stepanovConstraintPolynomial f a q l J d k k.isLt.le v
    unfold stepanovConstraintPolynomial
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    have hr : hassePowerQuotient f k.isLt.le ((c • v).1 j) =
        c • hassePowerQuotient f k.isLt.le (v.1 j) := by
      change hassePowerQuotient f k.isLt.le (c • v.1 j) = _
      exact (hassePowerQuotientLinearMap f hf k.isLt.le).map_smul c _
    have hs : hassePowerQuotient f
          (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) ((c • v).2 j) =
        c • hassePowerQuotient f
          (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega) (v.2 j) := by
      change hassePowerQuotient f _ (c • v.2 j) = _
      exact (hassePowerQuotientLinearMap f hf
        (show (k : ℕ) ≤ l + ((q - 1) / 2) by omega)).map_smul c _
    rw [hr, hs]
    simp only [smul_eq_C_mul]
    ring

/-- Exact scalar equation count of system (22). -/
theorem finrank_stepanovConstraintSystem
    {F : Type*} [Field F] (m l J d : ℕ) :
    finrank F ((k : Fin l) → Polynomial.degreeLT F
        (d + (k : ℕ) * (m - 1) + J)) =
      ∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J) := by
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro k _hk
  simpa using Module.finrank_eq_card_basis
    (Polynomial.degreeLT.basis F (d + (k : ℕ) * (m - 1) + J))

/-- Dimension-count existence theorem for a nonzero solution of all
constraints (22).  Its hypothesis is the exact source variable-versus-row
count, before the later numerical choice of `l` and `J`. -/
theorem exists_stepanovCoefficient_constraints_eq_zero
    {F : Type*} [Field F] (f : F[X]) (a : F)
    (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (q l J d : ℕ) (hd : 0 < d)
    (hdim : (∑ k : Fin l,
        (d + (k : ℕ) * (f.natDegree - 1) + J)) < 2 * J * d) :
    ∃ v : StepanovCoefficientSpace F J d,
      v ≠ 0 ∧ stepanovConstraintLinearMap f a hf hm q l J d hd v = 0 := by
  apply exists_ne_zero_solution_of_finrank_lt
  rw [finrank_stepanovConstraintSystem,
    finrank_stepanovCoefficientSpace]
  exact hdim

/-- A zero of the `k`th row of (22) forces the `k`th Hasse derivative of
the auxiliary polynomial to vanish at every point with quadratic value
`a`. -/
theorem stepanovConstraint_implies_hasse_eval_zero
    {F : Type*} [Field F] [Fintype F]
    {p n l J d k : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a x : F) (v : StepanovCoefficientSpace F J d)
    (hk : k < l) (hlq : l ≤ p ^ n)
    (ha : (f.eval x) ^ ((p ^ n - 1) / 2) = a)
    (hconstraint :
      stepanovConstraintPolynomial f a (p ^ n) l J d k hk.le v = 0) :
    (hasseDeriv k (stepanovAuxiliary f (p ^ n) l J d v)).eval x = 0 := by
  rw [stepanovAuxiliary_equation20 f v hk.le (hk.trans_le hlq)]
  rw [eval_mul]
  suffices hsum : (eval x) (∑ j : Fin J,
      (hassePowerQuotient f hk.le (v.1 j) +
        hassePowerQuotient f
          (show k ≤ l + ((p ^ n - 1) / 2) by omega) (v.2 j) *
            f ^ ((p ^ n - 1) / 2)) * X ^ ((j : ℕ) * p ^ n)) = 0 by
    rw [hsum, mul_zero]
  have hc := congrArg (eval x) hconstraint
  unfold stepanovConstraintPolynomial at hc
  simp only [eval_finsetSum, eval_mul, eval_add, eval_C, eval_pow, eval_X] at hc ⊢
  rw [ha]
  have hxq : x ^ (p ^ n) = x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have hjq (j : Fin J) : (j : ℕ) * p ^ n = p ^ n * (j : ℕ) :=
    Nat.mul_comm _ _
  simp_rw [hjq, pow_mul, hxq]
  simpa [mul_comm] using hc

/-- If the whole system (22) vanishes, every point where `f(x)` is zero
or has quadratic value `a` is a root of the auxiliary polynomial with
multiplicity at least `l`; this is implication (17). -/
theorem stepanovAuxiliary_uniform_rootMultiplicity
    {F : Type*} [Field F] [Fintype F]
    {p n l J d : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a : F) (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (hd : 0 < d) (hlq : l ≤ p ^ n)
    (v : StepanovCoefficientSpace F J d)
    (hconstraints :
      stepanovConstraintLinearMap f a hf hm (p ^ n) l J d hd v = 0)
    (x : F)
    (hx : f.eval x = 0 ∨
      (f.eval x) ^ ((p ^ n - 1) / 2) = a) :
    (X - C x) ^ l ∣ stepanovAuxiliary f (p ^ n) l J d v := by
  apply (hasseRootMultiplicityCriterion _ _ _).2
  intro k hk
  rcases hx with hx0 | hxa
  · rw [stepanovAuxiliary_equation20 f v hk.le (hk.trans_le hlq)]
    rw [eval_mul, eval_pow, hx0]
    have hlk : 0 < l - k := Nat.sub_pos_of_lt hk
    rw [zero_pow hlk.ne', zero_mul]
  · apply stepanovConstraint_implies_hasse_eval_zero
      hcard f a x v hk hlq hxa
    have hkzero := congrFun hconstraints ⟨k, hk⟩
    exact congrArg Subtype.val hkzero

/-- The source degree estimate for the Stepanov auxiliary polynomial.
This is the strict form of the estimate immediately preceding (14). -/
theorem stepanovAuxiliary_natDegree_lt
    {F : Type*} [Field F] (f : F[X])
    {q l J d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (v : StepanovCoefficientSpace F J d) :
    (stepanovAuxiliary f q l J d v).natDegree <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  let e := (q - 1) / 2
  have hcore : (stepanovAuxiliaryCore f q J d v).natDegree <
      d + e * f.natDegree + J * q := by
    unfold stepanovAuxiliaryCore
    have hsum : (∑ j : Fin J,
        ((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ e) *
          X ^ ((j : ℕ) * q)).natDegree ≤
        d + e * f.natDegree + J * q - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro j _hj
      have hr : (v.1 j : F[X]).natDegree < d := by
        by_cases hz : (v.1 j : F[X]) = 0
        · simp [hz, hd]
        · exact (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.1 (v.1 j).2)
      have hs : (v.2 j : F[X]).natDegree < d := by
        by_cases hz : (v.2 j : F[X]) = 0
        · simp [hz, hd]
        · exact (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.1 (v.2 j).2)
      have hterm : (((v.1 j : F[X]) + (v.2 j : F[X]) * f ^ e) *
          X ^ ((j : ℕ) * q)).natDegree <
          d + e * f.natDegree + J * q := by
        calc
          _ ≤ max (v.1 j : F[X]).natDegree
              ((v.2 j : F[X]) * f ^ e).natDegree + (j : ℕ) * q := by
            exact natDegree_mul_le.trans
              (Nat.add_le_add (natDegree_add_le _ _) (by simp))
          _ ≤ max (v.1 j : F[X]).natDegree
              ((v.2 j : F[X]).natDegree + e * f.natDegree) + (j : ℕ) * q := by
            gcongr
            exact natDegree_mul_le.trans
              (Nat.add_le_add_left natDegree_pow_le _)
          _ < d + e * f.natDegree + J * q := by
            have hmax : max (v.1 j : F[X]).natDegree
                ((v.2 j : F[X]).natDegree + e * f.natDegree) <
                d + e * f.natDegree := by
              apply max_lt
              · exact hr.trans_le (Nat.le_add_right _ _)
              · exact Nat.add_lt_add_right hs _
            exact Nat.add_lt_add hmax
              (Nat.mul_lt_mul_of_pos_right j.isLt hq)
      exact Nat.le_pred_of_lt hterm
    exact hsum.trans_lt (by omega)
  unfold stepanovAuxiliary
  calc
    _ ≤ l * f.natDegree + (stepanovAuxiliaryCore f q J d v).natDegree := by
      exact natDegree_mul_le.trans
        (Nat.add_le_add_right natDegree_pow_le _)
    _ < l * f.natDegree + (d + e * f.natDegree + J * q) :=
      Nat.add_lt_add_left hcore _
    _ = f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
      dsimp [e]
      ring

/-- Stepanov inequality (14), with the exact source parameter conditions.
The left side counts every zero of `f` together with every point where its
quadratic character has the prescribed value. -/
theorem stepanov_point_set_cardinality_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n l J d : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a : F) (hf : f ≠ 0) (hm : 0 < f.natDegree)
    (hd : 0 < d) (hl : 0 < l) (hlq : l ≤ p ^ n)
    (hqodd : Odd (p ^ n))
    (hsize : 2 * (d - 1) + f.natDegree < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f)
    (hdim : (∑ k : Fin l,
        (d + (k : ℕ) * (f.natDegree - 1) + J)) < 2 * J * d) :
    l * (Finset.univ.filter fun x : F =>
      f.eval x = 0 ∨ (f.eval x) ^ ((p ^ n - 1) / 2) = a).card <
      f.natDegree * (l + ((p ^ n - 1) / 2)) + d + J * (p ^ n) := by
  classical
  obtain ⟨v, hv, hconstraints⟩ :=
    exists_stepanovCoefficient_constraints_eq_zero
      f a hf hm (p ^ n) l J d hd hdim
  have hqoddF : Odd (Fintype.card F) := by
    rw [hcard]
    exact hqodd
  have hsizeF : 2 * (d - 1) + f.natDegree < Fintype.card F := by
    rw [hcard]
    exact hsize
  have haux : stepanovAuxiliary f (p ^ n) l J d v ≠ 0 := by
    simpa only [hcard] using
      (stepanovAuxiliary_ne_zero (f := f) (l := l) (J := J) (d := d)
        hf hd hqoddF hsizeF hf0 hnsq v hv)
  have hmul : l * (Finset.univ.filter fun x : F =>
      f.eval x = 0 ∨ (f.eval x) ^ ((p ^ n - 1) / 2) = a).card ≤
      (stepanovAuxiliary f (p ^ n) l J d v).natDegree := by
    apply card_mul_le_natDegree_of_uniform_rootMultiplicity _ haux _ hl
    intro x hx
    exact stepanovAuxiliary_uniform_rootMultiplicity
      hcard f a hf hm hd hlq v hconstraints x (Finset.mem_filter.mp hx).2
  exact hmul.trans_lt (stepanovAuxiliary_natDegree_lt f
    (pow_pos (Fact.out : p.Prime).pos n) hd v)

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.Parameters =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Uniform Stepanov parameters

The variable-and-constraint estimates following Harcos (2015), equation (22), with
parameters uniform in the extension degree; see Stepanov (1972).
-/

open scoped BigOperators

namespace KloostermanWeil.Stepanov

open Polynomial

/-- Closed form for the number of scalar equations contributed by the first
`l` Hasse-derivative rows. -/
theorem stepanov_constraint_sum_eq (l d m J : ℕ) :
    (∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J)) =
      l * (d + J) + (m - 1) * (l * (l - 1) / 2) := by
  have hconv : (∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J)) =
      ∑ k ∈ Finset.range l, (d + k * (m - 1) + J) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    simp [Finset.mem_range.mp hk]
  rw [hconv]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  rw [← Finset.sum_mul, Finset.sum_range_id]
  rw [Nat.mul_add]
  simp [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- A concrete integer parameter choice satisfying the strict homogeneous
dimension inequality after (22).  Here `d = ceil((q-m)/2)` is exactly the
source coefficient cutoff, while `J` is a uniform integral enlargement of
the source optimizing choice. -/
theorem stepanov_constraint_dimension_bound
    {q m l : ℕ} (hm : 3 < m) (hl : 0 < l)
    (hlsq : l * l ≤ q + 2 * l + 1)
    (hq : 100 * (m + 1) * l < q) :
    let d := (q - m) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (m + 1)
    (∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J)) < 2 * J * d := by
  dsimp
  rw [stepanov_constraint_sum_eq]
  have hqm : m < q := by nlinarith only [hm, hl, hq]
  have hqmsub : q - m + m = q := by omega
  have hdlo : q - m ≤ 2 * ((q - m) ⌈/⌉ 2) := by
    exact (ceilDiv_le_iff_le_mul (by omega)).1 le_rfl
  have hdhi : 2 * ((q - m) ⌈/⌉ 2) ≤ q - m + 1 := by
    simp only [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hJlo : l + 20 * (m + 1) ≤
      2 * ((l + 1) / 2 + 10 * (m + 1)) := by omega
  have hJhi : 2 * ((l + 1) / 2 + 10 * (m + 1)) ≤
      l + 1 + 20 * (m + 1) := by omega
  have hmone : m - 1 + 1 = m := by omega
  have hbasele : 100 * (m + 1) ≤ 100 * (m + 1) * l := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (100 * (m + 1)) hl
  have hqbase : 100 * (m + 1) < q := hbasele.trans_lt hq
  have hqsmall : 25 * (m + 1) * l < q := by nlinarith only [hq]
  have hqscaled := Nat.mul_lt_mul_of_pos_left hqbase
    (by positivity : 0 < 19 * m)
  have hmsmall : 20 * m * (m + 1) + (m - 1) < 19 * m * q := by
    nlinarith only [hqscaled, hm, hmone]
  have hbudget :
      20 * m * (m + 1) + 25 * (m + 1) * l + m <
        (19 * m + 20) * q := by
    nlinarith only [hmsmall, hqsmall, hmone]
  have htri : 2 * (l * (l - 1) / 2) ≤ l * (l - 1) :=
    Nat.mul_div_le _ _
  have hprodLower :
      (l + 20 * (m + 1)) * (q - m) ≤
        (2 * ((l + 1) / 2 + 10 * (m + 1))) *
          (2 * ((q - m) ⌈/⌉ 2)) :=
    Nat.mul_le_mul hJlo hdlo
  have hdterm :
      2 * (l * ((q - m) ⌈/⌉ 2)) ≤ l * (q - m + 1) := by
    nlinarith only [Nat.mul_le_mul_left l hdhi]
  have hJterm :
      2 * (l * ((l + 1) / 2 + 10 * (m + 1))) ≤
        l * (l + 1 + 20 * (m + 1)) := by
    nlinarith only [Nat.mul_le_mul_left l hJhi]
  have hmterm :
      2 * ((m - 1) * (l * (l - 1) / 2)) ≤
        (m - 1) * (l * (l - 1)) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (Nat.mul_le_mul_left (m - 1) htri)
  have hpoly :
      l * (q - m + 1) + l * (l + 1 + 20 * (m + 1)) +
          (m - 1) * (l * (l - 1)) <
        (l + 20 * (m + 1)) * (q - m) := by
    have hUsimp :
        l * (q - m + 1) + l * (l + 1 + 20 * (m + 1)) +
            (m - 1) * (l * (l - 1)) =
          l * q + m * (l * l) + 18 * m * l + 23 * l := by
      apply Nat.cast_injective (R := ℤ)
      push_cast
      rw [Nat.cast_sub hqm.le, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_sub (by omega : 1 ≤ l)]
      ring
    have hmlsq := Nat.mul_le_mul_left m hlsq
    have hUupper :
        l * q + m * (l * l) + 18 * m * l + 23 * l ≤
          l * q + m * (q + 2 * l + 1) + 18 * m * l + 23 * l := by
      omega
    rw [hUsimp]
    have hPalgebra :
        (l + 20 * (m + 1)) * (q - m) +
            (l * m + 20 * (m + 1) * m) =
          l * q + 20 * (m + 1) * q := by
      nlinarith only [hqmsub]
    have hstrict :
        (l * q + m * (q + 2 * l + 1) + 18 * m * l + 23 * l) +
            (l * m + 20 * (m + 1) * m) <
          l * q + 20 * (m + 1) * q := by
      nlinarith only [hbudget]
    omega
  have hdouble :
      2 * (l * (((q - m) ⌈/⌉ 2) +
            ((l + 1) / 2 + 10 * (m + 1))) +
          (m - 1) * (l * (l - 1) / 2)) <
        (2 * ((l + 1) / 2 + 10 * (m + 1))) *
          (2 * ((q - m) ⌈/⌉ 2)) := by
    nlinarith only [hdterm, hJterm, hmterm, hpoly, hprodLower]
  nlinarith only [hdouble]

/-- All elementary side conditions for the square-root-scale choice of the
Stepanov parameters. -/
theorem stepanov_sqrt_parameters
    {q m : ℕ} (hm : 3 < m)
    (hq : 100 * (m + 1) * (Nat.sqrt q + 1) < q) :
    let l := Nat.sqrt q + 1
    let d := (q - m) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (m + 1)
    0 < d ∧ 0 < l ∧ l ≤ q ∧
      2 * (d - 1) + m < q ∧
      (∑ k : Fin l, (d + (k : ℕ) * (m - 1) + J)) < 2 * J * d := by
  dsimp
  have hqm : m < q := by nlinarith only [hm, hq]
  have hspos : 0 < Nat.sqrt q + 1 := by omega
  have hsle : Nat.sqrt q + 1 ≤ q := by
    have hscale : Nat.sqrt q + 1 ≤
        100 * (m + 1) * (Nat.sqrt q + 1) := by
      nlinarith only [hm]
    exact hscale.trans (Nat.le_of_lt hq)
  have hlsq : (Nat.sqrt q + 1) * (Nat.sqrt q + 1) ≤
      q + 2 * (Nat.sqrt q + 1) + 1 := by
    have hs := Nat.sqrt_le q
    nlinarith only [hs]
  have hdpos : 0 < (q - m) ⌈/⌉ 2 := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    have : 2 ≤ q - m + 1 := by omega
    omega
  have hdhi : 2 * ((q - m) ⌈/⌉ 2) ≤ q - m + 1 := by
    simp only [Nat.ceilDiv_eq_add_pred_div]
    omega
  refine ⟨hdpos, hspos, hsle, ?_, ?_⟩
  · omega
  · exact stepanov_constraint_dimension_bound hm hspos hlsq hq

/-- Equation (14) with every parameter instantiated at square-root scale.
This is the high-extension-degree estimate used in the
subsequent point-count argument. -/
theorem stepanov_point_set_sqrt_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (f : F[X]) (a : F) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hqodd : Odd (p ^ n))
    (hlarge : 100 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    let q := p ^ n
    let l := Nat.sqrt q + 1
    let d := (q - f.natDegree) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (f.natDegree + 1)
    l * (Finset.univ.filter fun x : F =>
      f.eval x = 0 ∨ (f.eval x) ^ ((q - 1) / 2) = a).card <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  dsimp
  obtain ⟨hd, hl, hlq, hsize, hdim⟩ :=
    stepanov_sqrt_parameters hm hlarge
  exact stepanov_point_set_cardinality_bound hcard f a hf (by omega)
    hd hl hlq hqodd hsize hf0 hnsq hdim

/-- The elementary final simplification of the instantiated degree bound:
the raw equation-(14) right side gives a uniform square-root error. -/
theorem stepanov_raw_bound_to_sqrt
    {q m S : ℕ}
    (hm : 3 < m)
    (hlarge : 100 * (m + 1) * (Nat.sqrt q + 1) < q)
    (hraw : (Nat.sqrt q + 1) * S <
      m * ((Nat.sqrt q + 1) + ((q - 1) / 2)) +
        ((q - m) ⌈/⌉ 2) +
          (((Nat.sqrt q + 2) / 2 + 10 * (m + 1)) * q)) :
    S < (q + 1) / 2 + 40 * (m + 1) * (Nat.sqrt q + 1) := by
  let l := Nat.sqrt q + 1
  let d := (q - m) ⌈/⌉ 2
  let J := (l + 1) / 2 + 10 * (m + 1)
  have hqpos : 0 < q := by nlinarith only [hlarge]
  have hlpos : 0 < l := by dsimp [l]; omega
  have hqm : m < q := by nlinarith only [hm, hlarge]
  have hsqrt : q < l * l := by
    dsimp [l]
    exact Nat.lt_succ_sqrt q
  have hdhi : 2 * d ≤ q - m + 1 := by
    dsimp [d]
    simp only [Nat.ceilDiv_eq_add_pred_div]
    omega
  have hJhi : 2 * J ≤ l + 1 + 20 * (m + 1) := by
    dsimp [J]
    omega
  have hhalfm : 2 * ((q - 1) / 2) ≤ q - 1 := Nat.mul_div_le _ _
  have hhalfLower : q ≤ 2 * ((q + 1) / 2) := by omega
  have hhalfLowerL := Nat.mul_le_mul_left l hhalfLower
  have hJhiq := Nat.mul_le_mul_right q hJhi
  have hsqrtM := Nat.mul_lt_mul_of_pos_left hsqrt
    (by positivity : 0 < 80 * (m + 1))
  have hRdouble :
      2 * (m * (l + ((q - 1) / 2)) + d + J * q) ≤
        2 * m * l + m * (q - 1) + (q - m + 1) +
          (l + 1 + 20 * (m + 1)) * q := by
    nlinarith only [hdhi, hJhiq, hhalfm]
  have hBdouble :
      l * q + 80 * (m + 1) * q ≤
        2 * (l * ((q + 1) / 2 + 40 * (m + 1) * l)) := by
    have hleft : l * q ≤ 2 * l * ((q + 1) / 2) := by
      calc
        l * q ≤ l * (2 * ((q + 1) / 2)) := hhalfLowerL
        _ = 2 * l * ((q + 1) / 2) := by ring
    have hright : 80 * (m + 1) * q ≤
        80 * (m + 1) * (l * l) := hsqrtM.le
    calc
      l * q + 80 * (m + 1) * q ≤
          2 * l * ((q + 1) / 2) + 80 * (m + 1) * (l * l) :=
        Nat.add_le_add hleft hright
      _ = 2 * (l * ((q + 1) / 2 + 40 * (m + 1) * l)) := by ring
  have hRtoB :
      2 * m * l + m * (q - 1) + (q - m + 1) +
          (l + 1 + 20 * (m + 1)) * q <
        l * q + 80 * (m + 1) * q := by
    have hlq : l ≤ q := by
      dsimp [l] at hlarge ⊢
      have : Nat.sqrt q + 1 ≤
          100 * (m + 1) * (Nat.sqrt q + 1) := by nlinarith only [hm]
      exact this.trans (Nat.le_of_lt hlarge)
    have hmlq := Nat.mul_le_mul_left (2 * m) hlq
    have hmhalf : m * (q - 1) ≤ m * q :=
      Nat.mul_le_mul_left m (Nat.sub_le q 1)
    have hqsub : q - m + 1 ≤ q := by omega
    have hexpand :
        (l + 1 + 20 * (m + 1)) * q =
          l * q + (20 * m + 21) * q := by ring
    rw [hexpand]
    nlinarith only [hmlq, hmhalf, hqsub, hm]
  have htarget :
      m * (l + ((q - 1) / 2)) + d + J * q ≤
        l * ((q + 1) / 2 + 40 * (m + 1) * l) := by
    nlinarith only [hRdouble, hBdouble, hRtoB]
  exact (Nat.mul_lt_mul_left hlpos).mp (hraw.trans_le htarget)

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.Defect =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Square-root point-count estimates

Combines the auxiliary polynomial with Euler’s criterion to bound two combinations of
the curve’s point-count fibers. Reference: Harcos (2015), §5, equations (11)–(14);
Stepanov (1972).
-/

open Polynomial

namespace KloostermanWeil.Stepanov

/-- A polynomial of the form `h²-k` with `h'=-1`, nonzero `k`, and odd
characteristic is separable.  The proof supplies the Bézout identity
explicitly. -/
theorem separable_sq_sub_C_of_derivative_eq_neg_one
    {F : Type*} [Field F] (h : F[X]) (k : F)
    (hh : derivative h = -1) (hk : k ≠ 0)
    (h2 : (2 : F) ≠ 0) : (h ^ 2 - C k).Separable := by
  rw [separable_def']
  let A : F[X] := C (-k⁻¹)
  let B : F[X] := C (-(2 * k)⁻¹) * h
  refine ⟨A, B, ?_⟩
  have hk2 : (2 : F) * k ≠ 0 := mul_ne_zero h2 hk
  have hder : derivative (h ^ 2 - C k) = C (-2) * h := by
    rw [derivative_sub, derivative_pow, derivative_C, hh]
    simp only [Nat.cast_ofNat, pow_succ, pow_zero, sub_zero]
    simp [C_neg]
  rw [hder]
  dsimp [A, B]
  have hkinv : k⁻¹ * k = 1 := inv_mul_cancel₀ hk
  have hcoef : (-(2 * k)⁻¹) * (-2) = k⁻¹ := by
    field_simp
  have hneg : (-k⁻¹) * k = -1 := by rw [neg_mul, hkinv]
  calc
    C (-k⁻¹) * (h ^ 2 - C k) +
        C (-(2 * k)⁻¹) * h * (C (-2) * h) =
      C (-k⁻¹) * h ^ 2 - C ((-k⁻¹) * k) +
        C ((-(2 * k)⁻¹) * (-2)) * h ^ 2 := by
          rw [C_mul, C_mul]
          ring
    _ = C (-k⁻¹) * h ^ 2 - C (-1) + C k⁻¹ * h ^ 2 := by
      rw [hcoef, hneg]
    _ = 1 := by
      simp [C_neg]

/-- A separable polynomial of positive degree cannot be a nonzero scalar
times a square. -/
theorem not_isScalarSquare_of_separable
    {F : Type*} [Field F] (f : F[X])
    (hsep : f.Separable) (hdeg : 0 < f.natDegree) :
    ¬ IsScalarSquare f := by
  intro hs
  obtain ⟨c, hc, g, rfl⟩ := hs
  have hgunit : IsUnit g := by
    apply isUnit_of_self_mul_dvd_separable hsep
    refine ⟨C c, ?_⟩
    ring
  have hfun : IsUnit (C c * g ^ 2) :=
    (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).mul
      (hgunit.pow 2)
  have hndeg := natDegree_eq_zero_of_isUnit hfun
  omega

/-- The raw one-sided Stepanov bound for `N₀+N₁`. -/
theorem stepanov_zero_or_one_raw_bound
    {F : Type*} [Field F] [Fintype F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    let q := p ^ n
    let l := Nat.sqrt q + 1
    let d := (q - f.natDegree) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (f.natDegree + 1)
    l * (quadraticZeroOrValueFinset f 1).card <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  classical
  dsimp
  have hqodd : Odd (p ^ n) := hpodd.pow
  have hqoddF : Odd (Fintype.card F) := by simpa [hcard] using hqodd
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    obtain ⟨k, hk⟩ := hpodd
    omega
  rw [quadraticZeroOrOne_eq_stepanovValueFinset hF hqoddF]
  unfold stepanovValueFinset
  simpa only [hcard] using
    stepanov_point_set_sqrt_bound hcard f (1 : F) hf hm hqodd
      hlarge hf0 hnsq

/-- The raw one-sided Stepanov bound for `N₀+N₋₁`. -/
theorem stepanov_zero_or_neg_one_raw_bound
    {F : Type*} [Field F] [Fintype F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    let q := p ^ n
    let l := Nat.sqrt q + 1
    let d := (q - f.natDegree) ⌈/⌉ 2
    let J := (l + 1) / 2 + 10 * (f.natDegree + 1)
    l * (quadraticZeroOrValueFinset f (-1)).card <
      f.natDegree * (l + ((q - 1) / 2)) + d + J * q := by
  classical
  dsimp
  have hqodd : Odd (p ^ n) := hpodd.pow
  have hqoddF : Odd (Fintype.card F) := by simpa [hcard] using hqodd
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    obtain ⟨k, hk⟩ := hpodd
    omega
  rw [quadraticZeroOrNegOne_eq_stepanovValueFinset hF hqoddF]
  unfold stepanovValueFinset
  simpa only [hcard] using
    stepanov_point_set_sqrt_bound hcard f (-1 : F) hf hm hqodd
      hlarge hf0 hnsq

/-- Explicit square-root form of the `N₀+N₁` estimate. -/
theorem stepanov_zero_or_one_sqrt_bound
    {F : Type*} [Field F] [Fintype F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    (quadraticZeroOrValueFinset f 1).card <
      (p ^ n + 1) / 2 +
        40 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) := by
  classical
  apply stepanov_raw_bound_to_sqrt hm hlarge
  exact stepanov_zero_or_one_raw_bound hcard hpodd f hf hm
    hlarge hf0 hnsq

/-- Explicit square-root form of the `N₀+N₋₁` estimate. -/
theorem stepanov_zero_or_neg_one_sqrt_bound
    {F : Type*} [Field F] [Fintype F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    (quadraticZeroOrValueFinset f (-1)).card <
      (p ^ n + 1) / 2 +
        40 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) := by
  classical
  apply stepanov_raw_bound_to_sqrt hm hlarge
  exact stepanov_zero_or_neg_one_raw_bound hcard hpodd f hf hm
    hlarge hf0 hnsq

/-- Pure arithmetic form of the passage from the two one-sided estimates to
the square-versus-nonsquare defect. -/
theorem abs_character_fiber_defect_lt
    {q A B N0 N1 Nm E : ℕ}
    (hqodd : Odd q)
    (hpart : N0 + N1 + Nm = q)
    (hAeq : A = N0 + N1) (hBeq : B = N0 + Nm)
    (hA : A < (q + 1) / 2 + E)
    (hB : B < (q + 1) / 2 + E) :
    |(N1 : ℤ) - (Nm : ℤ)| < (2 * E + 1 : ℕ) := by
  obtain ⟨k, hk⟩ := hqodd
  by_cases hle : N1 ≤ Nm
  · rw [abs_of_nonpos]
    · push_cast
      omega
    · exact sub_nonpos.mpr (by exact_mod_cast hle)
  · rw [abs_of_pos]
    · push_cast
      omega
    · exact sub_pos.mpr (by exact_mod_cast (Nat.lt_of_not_ge hle))

/-- Uniform high-extension-field point-count estimate obtained from the two
Stepanov fibers.  Its constant is independent of the extension degree. -/
theorem stepanov_hyperelliptic_defect_high_field
    {F : Type*} [Field F] [Fintype F]
    {p n : ℕ} [Fact p.Prime] [CharP F p]
    (hcard : Fintype.card F = p ^ n)
    (hpodd : Odd p)
    (f : F[X]) (hf : f ≠ 0) (hm : 3 < f.natDegree)
    (hlarge : 100 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1) < p ^ n)
    (hf0 : f.coeff 0 ≠ 0) (hnsq : ¬ IsScalarSquare f) :
    |((hyperellipticAffinePointFinset f).card : ℤ) - (p ^ n : ℕ)| <
      (80 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) + 1 : ℕ) := by
  classical
  have hqodd : Odd (p ^ n) := hpodd.pow
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    obtain ⟨k, hk⟩ := hpodd
    omega
  have hcardZ : ((p ^ n : ℕ) : ℤ) = (Fintype.card F : ℤ) := by
    exact_mod_cast hcard.symm
  rw [hcardZ, hyperellipticAffinePoint_defect_eq hF]
  have hpart := quadraticValueFinset_card_partition f
  rw [hcard] at hpart
  have hAeq := quadraticZeroOrValueFinset_card f (by norm_num : (1 : ℤ) ≠ 0)
  have hBeq := quadraticZeroOrValueFinset_card f (by norm_num : (-1 : ℤ) ≠ 0)
  have hA := stepanov_zero_or_one_sqrt_bound hcard hpodd f hf hm
    hlarge hf0 hnsq
  have hB := stepanov_zero_or_neg_one_sqrt_bound hcard hpodd f hf hm
    hlarge hf0 hnsq
  have h := abs_character_fiber_defect_lt hqodd hpart hAeq hBeq hA hB
  have herr : 2 * (40 * (f.natDegree + 1) *
      (Nat.sqrt (p ^ n) + 1)) + 1 =
      80 * (f.natDegree + 1) * (Nat.sqrt (p ^ n) + 1) + 1 := by
    ring
  rw [herr] at h
  exact h

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.SpecializedCurve =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# The Artin–Schreier Kloosterman curve

Specializes the point-count argument to `y² = (x^p-x)²-4c` over finite extensions,
following Harcos (2015), equation (3).
-/

open Polynomial

namespace KloostermanWeil.Stepanov

/-- The additive Artin–Schreier polynomial `X^p-X`. -/
noncomputable def kloostermanArtinSchreier (p n : ℕ) [Fact p.Prime] :
    (GaloisField p n)[X] := X ^ p - X

/-- The affine curve polynomial occurring in Harcos equation (3). -/
noncomputable def kloostermanCurvePolynomial (p n : ℕ) [Fact p.Prime]
    (c : ZMod p) : (GaloisField p n)[X] :=
  (kloostermanArtinSchreier p n) ^ 2 -
    C (algebraMap (ZMod p) (GaloisField p n) (4 * c))

/-- The Artin–Schreier polynomial has derivative `-1`. -/
theorem derivative_kloostermanArtinSchreier (p n : ℕ) [Fact p.Prime] :
    derivative (kloostermanArtinSchreier p n) = -1 := by
  unfold kloostermanArtinSchreier
  rw [derivative_sub, derivative_X_pow, derivative_X]
  have hpzero : (p : GaloisField p n) = 0 := CharP.cast_eq_zero _ p
  rw [hpzero]
  simp

/-- The exact degree of `X^p-X`. -/
theorem natDegree_kloostermanArtinSchreier (p n : ℕ) [Fact p.Prime] :
    (kloostermanArtinSchreier p n).natDegree = p := by
  unfold kloostermanArtinSchreier
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · exact natDegree_X_pow p
  · rw [natDegree_X_pow, natDegree_X]
    exact (show p.Prime from Fact.out).one_lt

/-- Harcos's curve polynomial has degree exactly `2p`. -/
theorem natDegree_kloostermanCurvePolynomial
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) :
    (kloostermanCurvePolynomial p n c).natDegree = 2 * p := by
  unfold kloostermanCurvePolynomial
  rw [natDegree_sub_C, natDegree_pow,
    natDegree_kloostermanArtinSchreier]

/-- In odd prime characteristic, the scalar `4c` stays nonzero in every
finite extension whenever `c` is nonzero. -/
theorem map_four_mul_ne_zero
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    algebraMap (ZMod p) (GaloisField p n) (4 * c) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := hp.odd_iff.mp hpodd
  have hpne2 : p ≠ 2 := by omega
  have h4p : ¬ p ∣ 4 := by
    intro hd
    have hp2 : p ∣ 2 := by
      have hpow : p ∣ 2 ^ 2 := by
        simpa [pow_two] using hd
      exact hp.dvd_of_dvd_pow hpow
    have hpeq : p = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one
    exact hpne2 hpeq
  have h4z : (4 : ZMod p) ≠ 0 := by
    exact fun h => h4p ((CharP.cast_eq_zero_iff (ZMod p) p 4).mp h)
  have h4c : (4 : ZMod p) * c ≠ 0 := mul_ne_zero h4z hc
  intro hz
  apply h4c
  apply FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p n)
  simpa using hz

/-- The constant coefficient needed by the Stepanov construction is
nonzero. -/
theorem coeff_zero_kloostermanCurvePolynomial_ne_zero
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    (kloostermanCurvePolynomial p n c).coeff 0 ≠ 0 := by
  have hmap := map_four_mul_ne_zero p n hpodd c hc
  have hp0 : p ≠ 0 := (show p.Prime from Fact.out).ne_zero
  simpa [kloostermanCurvePolynomial, kloostermanArtinSchreier,
    coeff_zero_eq_eval_zero, hp0] using neg_ne_zero.mpr hmap

/-- The curve polynomial is separable. -/
theorem separable_kloostermanCurvePolynomial
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    (kloostermanCurvePolynomial p n c).Separable := by
  apply separable_sq_sub_C_of_derivative_eq_neg_one
  · exact derivative_kloostermanArtinSchreier p n
  · exact map_four_mul_ne_zero p n hpodd c hc
  · intro htwo
    have hpdiv : p ∣ 2 :=
      (CharP.cast_eq_zero_iff (GaloisField p n) p 2).mp htwo
    have hp : p.Prime := Fact.out
    have hp3 : 3 ≤ p := hp.odd_iff.mp hpodd
    have hpne2 : p ≠ 2 := by omega
    have hpeq : p = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hpdiv |>.resolve_left hp.ne_one
    exact hpne2 hpeq

/-- The separable positive-degree curve polynomial is not a scalar square,
which is the exact nondegeneracy hypothesis in Stepanov's theorem. -/
theorem not_isScalarSquare_kloostermanCurvePolynomial
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    ¬ IsScalarSquare (kloostermanCurvePolynomial p n c) := by
  apply not_isScalarSquare_of_separable _
    (separable_kloostermanCurvePolynomial p n hpodd c hc)
  rw [natDegree_kloostermanCurvePolynomial]
  have hp : 0 < p := (show p.Prime from Fact.out).pos
  omega

/-- Uniform high-extension estimate for the exact curve in Harcos equation
(3).  The constant depends on `p` but not on the extension degree `n`. -/
theorem kloostermanCurve_defect_high_extension
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) (hn : n ≠ 0)
    (hlarge : 100 * (2 * p + 1) * (Nat.sqrt (p ^ n) + 1) < p ^ n) :
    letI := Fintype.ofFinite (GaloisField p n)
    |((hyperellipticAffinePointFinset
        (kloostermanCurvePolynomial p n c)).card : ℤ) - (p ^ n : ℕ)| <
      (80 * (2 * p + 1) * (Nat.sqrt (p ^ n) + 1) + 1 : ℕ) := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n hn
  let f := kloostermanCurvePolynomial p n c
  have hdeg : f.natDegree = 2 * p :=
    natDegree_kloostermanCurvePolynomial p n c
  have hf : f ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hdeg
    have hp : 0 < p := (show p.Prime from Fact.out).pos
    omega
  have hm : 3 < f.natDegree := by
    rw [hdeg]
    have hp : 2 ≤ p := (show p.Prime from Fact.out).two_le
    omega
  have h := stepanov_hyperelliptic_defect_high_field hcard hpodd f hf hm
    (by simpa [hdeg] using hlarge)
    (coeff_zero_kloostermanCurvePolynomial_ne_zero p n hpodd c hc)
    (not_isScalarSquare_kloostermanCurvePolynomial p n hpodd c hc)
  simpa [f, hdeg] using h

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.CurveTrace =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Trace parametrization of the Kloosterman curve

Relates the curve `y² = (x^p-x)²-4c` to the unit parametrization `x^p-x = t+c/t` in
odd characteristic. Reference: Harcos (2015), equation (3).
-/

namespace KloostermanWeil.Stepanov

open scoped BigOperators
open Polynomial

/-- Affine points on the quadratic Artin–Schreier curve. -/
abbrev QuadraticArtinCurvePoints {F : Type*} [Field F]
    (p : ℕ) (c : F) :=
  {z : F × F // z.2 ^ 2 = (z.1 ^ p - z.1) ^ 2 - 4 * c}

/-- Unit-parameter points satisfying the Artin–Schreier equation. -/
abbrev ArtinUnitPoints {F : Type*} [Field F]
    (p : ℕ) (c : F) :=
  {z : F × Fˣ // z.1 ^ p - z.1 = (z.2 : F) + c / (z.2 : F)}

/-- A change of variables between curve points and unit-parameter points. -/
noncomputable def quadraticArtinCurveEquivUnitPoints
    {F : Type*} [Field F] (p : ℕ) (c : F) (hc : c ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    QuadraticArtinCurvePoints p c ≃ ArtinUnitPoints p c where
  toFun z := by
    let u := z.1.1 ^ p - z.1.1
    let t : F := (u + z.1.2) / 2
    have ht : t ≠ 0 := by
      intro htz
      have hsum : u + z.1.2 = 0 := (div_eq_zero_iff).mp htz |>.resolve_right h2
      have hy : z.1.2 = -u := by linear_combination hsum
      have hz := z.2
      dsimp [u] at hy ⊢
      rw [hy] at hz
      have h4 : (4 : F) ≠ 0 := by
        rw [show (4 : F) = 2 * 2 by norm_num]
        exact mul_ne_zero h2 h2
      apply hc
      apply (mul_eq_zero.mp ?_).resolve_left h4
      linear_combination hz
    refine ⟨(z.1.1, Units.mk0 t ht), ?_⟩
    change u = t + c / t
    have hz := z.2
    have hprod : (u + z.1.2) * (u - z.1.2) = 4 * c := by
      dsimp [u] at hz ⊢
      linear_combination -hz
    have hquot : c / t = (u - z.1.2) / 2 := by
      apply (div_eq_iff ht).2
      dsimp [t]
      field_simp [h2]
      dsimp [u] at hprod
      linear_combination -hprod
    rw [hquot]
    dsimp [t]
    field_simp [h2]
    ring
  invFun z := by
    let u := z.1.1 ^ p - z.1.1
    let t : F := z.1.2
    refine ⟨(z.1.1, 2 * t - u), ?_⟩
    change (2 * t - u) ^ 2 = u ^ 2 - 4 * c
    have hz := z.2
    change u = t + c / t at hz
    have ht : t ≠ 0 := z.1.2.ne_zero
    field_simp at hz
    linear_combination -4 * hz
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp
      field_simp [h2]
      ring
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Units.ext
      dsimp
      field_simp [h2]
      ring

/-- Decompose unit-parameter points into Artin–Schreier fibers. -/
noncomputable def artinUnitEquivSigmaFiber
    (p n : ℕ) [Fact p.Prime] (c : GaloisField p n) :
    ArtinUnitPoints p c ≃
      (t : (GaloisField p n)ˣ) ×
        ArtinSchreierFiber p n ((t : GaloisField p n) + c / (t : GaloisField p n)) where
  toFun z := ⟨z.1.2, ⟨z.1.1, by
    rw [artinSchreierLinear_apply]
    exact z.2⟩⟩
  invFun z := ⟨(z.2.1, z.1), by
    rw [← artinSchreierLinear_apply]
    exact z.2.2⟩
  left_inv z := by rfl
  right_inv z := by rfl

open Classical in
theorem card_artinSchreierFiber
    (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0)
    (b : GaloisField p n) :
    Nat.card (ArtinSchreierFiber p n b) =
      if Algebra.trace (ZMod p) (GaloisField p n) b = 0 then p else 0 := by
  split_ifs with hb
  · exact card_artinSchreierFiber_of_trace_eq_zero p n hn b hb
  · have : IsEmpty (ArtinSchreierFiber p n b) := ⟨by
      intro x
      have hmem : b ∈ (artinSchreierLinear p n).range := ⟨x, x.2⟩
      rw [artin_range_eq_trace_ker p n hn, LinearMap.mem_ker] at hmem
      exact hb hmem⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

theorem sum_stdAddChar_mul (p : ℕ) [NeZero p] [Fact p.Prime]
    (A : ZMod p) :
    (∑ m : ZMod p, ZMod.stdAddChar (m * A)) =
      if A = 0 then (p : ℂ) else 0 := by
  by_cases hA : A = 0
  · subst A
    simp [ZMod.card p]
  · rw [if_neg hA]
    simpa [mul_comm] using
      (AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hA))

/-- An extension-field character sum indexed by a prime-field scalar. -/
noncomputable def extensionKloostermanScalarSum
    (p n : ℕ) [Fact p.Prime] (c : GaloisField p n) (m : ZMod p) : ℂ :=
  by
    classical
    letI := Fintype.ofFinite (GaloisField p n)
    exact ∑ t : (GaloisField p n)ˣ,
      ZMod.stdAddChar
        (m * Algebra.trace (ZMod p) (GaloisField p n)
          ((t : GaloisField p n) + c / (t : GaloisField p n)))

theorem card_quadraticArtinCurve_eq_scalarSums
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p) (hn : n ≠ 0)
    (c : GaloisField p n) (hc : c ≠ 0) :
    (Nat.card (QuadraticArtinCurvePoints p c) : ℂ) =
      ∑ m : ZMod p, extensionKloostermanScalarSum p n c m := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  let : NeZero p := ⟨(show p.Prime from Fact.out).ne_zero⟩
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro htwo
    have hpdiv : p ∣ 2 :=
      (CharP.cast_eq_zero_iff (GaloisField p n) p 2).mp htwo
    have hp : p.Prime := Fact.out
    have hp3 : 3 ≤ p := hp.odd_iff.mp hpodd
    have hpne2 : p ≠ 2 := by omega
    have hpeq : p = 2 :=
      (Nat.dvd_prime Nat.prime_two).mp hpdiv |>.resolve_left hp.ne_one
    exact hpne2 hpeq
  rw [Nat.card_congr (quadraticArtinCurveEquivUnitPoints p c hc h2)]
  rw [Nat.card_congr (artinUnitEquivSigmaFiber p n c)]
  rw [Nat.card_sigma]
  simp_rw [card_artinSchreierFiber p n hn]
  push_cast
  simp_rw [← sum_stdAddChar_mul p]
  rw [Finset.sum_comm]
  simp [extensionKloostermanScalarSum]

theorem eval_kloostermanCurvePolynomial
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) (x : GaloisField p n) :
    (kloostermanCurvePolynomial p n c).eval x =
      (x ^ p - x) ^ 2 - 4 * algebraMap (ZMod p) (GaloisField p n) c := by
  simp only [kloostermanCurvePolynomial, kloostermanArtinSchreier,
    eval_sub, eval_pow, eval_X, eval_C]
  rw [map_mul]
  rw [map_ofNat]

theorem card_quadraticArtinCurve_eq_hyperelliptic
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) :
    letI := Fintype.ofFinite (GaloisField p n)
    Nat.card (QuadraticArtinCurvePoints p
      (algebraMap (ZMod p) (GaloisField p n) c)) =
      (hyperellipticAffinePointFinset
        (kloostermanCurvePolynomial p n c)).card := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  rw [Nat.card_eq_fintype_card]
  let s := hyperellipticAffinePointFinset
    (kloostermanCurvePolynomial p n c)
  let e : QuadraticArtinCurvePoints p
      (algebraMap (ZMod p) (GaloisField p n) c) ≃ ↑s :=
    { toFun := fun z => ⟨z.1, by
        simpa [s, hyperellipticAffinePointFinset,
          eval_kloostermanCurvePolynomial] using z.2⟩
      invFun := fun z => ⟨z.1, by
        simpa [s, hyperellipticAffinePointFinset,
          eval_kloostermanCurvePolynomial] using z.2⟩
      left_inv := fun z => by rfl
      right_inv := fun z => by rfl }
  calc
    Fintype.card (QuadraticArtinCurvePoints p
        (algebraMap (ZMod p) (GaloisField p n) c)) = Fintype.card ↑s :=
      Fintype.card_congr e
    _ = s.card := Fintype.card_coe s

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.ScalarExtensionSum =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Extension-field sums and trace scaling

Connects Carlitz’s extension sums (1969) to the trace formulation used in Harcos
(2015), §3.
-/

namespace KloostermanWeil.Stepanov

open scoped BigOperators
open KloostermanWeil.Carlitz

/-- The two-coefficient Kloosterman sum over units of the chosen finite extension. -/
noncomputable def extensionKloostermanAB
    (p n : ℕ) [Fact p.Prime]
    (A B : GaloisField p n) : ℂ := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  exact ∑ u : (GaloisField p n)ˣ,
    psiExt p n
      (A * (u : GaloisField p n) + B * (u : GaloisField p n)⁻¹)

theorem scalarTraceSum_eq_extensionKloostermanAB
    (p n : ℕ) [Fact p.Prime]
    (c : GaloisField p n) (m : ZMod p) :
    extensionKloostermanScalarSum p n c m =
      extensionKloostermanAB p n
        (algebraMap (ZMod p) (GaloisField p n) m)
        (algebraMap (ZMod p) (GaloisField p n) m * c) := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  unfold extensionKloostermanScalarSum extensionKloostermanAB
  apply Finset.sum_congr rfl
  intro u hu
  apply congrArg ZMod.stdAddChar
  change m • (Algebra.trace (ZMod p) (GaloisField p n))
      ((u : GaloisField p n) + c / (u : GaloisField p n)) = _
  rw [← LinearMap.map_smul]
  congr 1
  simp only [Algebra.smul_def]
  field_simp

theorem Kext_eq_extensionKloostermanAB_one
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    Kext p n t =
      extensionKloostermanAB p n
        1 (algebraMap (ZMod p) (GaloisField p n) t) := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  unfold Kext extensionKloostermanAB
  rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun x : GaloisField p n =>
      if x = 0 then (0 : ℂ)
      else psiExt p n
        (x + algebraMap (ZMod p) (GaloisField p n) t * x⁻¹)) 0]
  simp only [if_pos, zero_add]
  have hsub :
      (∑ x : {x : GaloisField p n // x ≠ 0},
        if x.1 = 0 then (0 : ℂ)
        else psiExt p n
          (x.1 + algebraMap (ZMod p) (GaloisField p n) t * x.1⁻¹)) =
      ∑ x : {x : GaloisField p n // x ≠ 0},
        psiExt p n
          (x.1 + algebraMap (ZMod p) (GaloisField p n) t * x.1⁻¹) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [if_neg x.property]
  rw [hsub]
  refine Fintype.sum_equiv unitsEquivNeZero.symm
    (fun x : {x : GaloisField p n // x ≠ 0} =>
      psiExt p n
        (x.1 + algebraMap (ZMod p) (GaloisField p n) t * x.1⁻¹))
    (fun u : (GaloisField p n)ˣ =>
      psiExt p n
        (1 * (u : GaloisField p n) +
          algebraMap (ZMod p) (GaloisField p n) t *
            (u : GaloisField p n)⁻¹)) ?_
  intro x
  simp

theorem scale_arg
    {F : Type*} [Field F] (M C U : F) (hM : M ≠ 0) :
    M * U + (M * C) * U⁻¹ =
      M * U + (M ^ 2 * C) * (M * U)⁻¹ := by
  rw [mul_inv_rev]
  have htail :
      (M ^ 2 * C) * (U⁻¹ * M⁻¹) =
        (M * C) * U⁻¹ := by
    calc
      (M ^ 2 * C) * (U⁻¹ * M⁻¹) =
          (M * M⁻¹) * ((M * C) * U⁻¹) := by
            ring
      _ = (M * C) * U⁻¹ := by
        rw [mul_inv_cancel₀ hM, one_mul]
  rw [htail]

/-- The extension Kloosterman sum written over the whole field with zero omitted. -/
noncomputable def extensionKloostermanAB0
    (p n : ℕ) [Fact p.Prime]
    (A B : GaloisField p n) : ℂ := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  exact ∑ x : GaloisField p n,
    if x = 0 then 0
    else psiExt p n (A * x + B * x⁻¹)

theorem extensionKloostermanAB_eq_AB0
    (p n : ℕ) [Fact p.Prime]
    (A B : GaloisField p n) :
    extensionKloostermanAB p n A B =
      extensionKloostermanAB0 p n A B := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  unfold extensionKloostermanAB extensionKloostermanAB0
  rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun x : GaloisField p n =>
      if x = 0 then (0 : ℂ) else psiExt p n (A * x + B * x⁻¹)) 0]
  simp only [if_pos, zero_add]
  have hsub :
      (∑ x : {x : GaloisField p n // x ≠ 0},
        if x.1 = 0 then (0 : ℂ)
        else psiExt p n (A * x.1 + B * x.1⁻¹)) =
      ∑ x : {x : GaloisField p n // x ≠ 0},
        psiExt p n (A * x.1 + B * x.1⁻¹) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [if_neg x.property]
  rw [hsub]
  exact Fintype.sum_equiv unitsEquivNeZero
    (fun u : (GaloisField p n)ˣ =>
      psiExt p n
        (A * (u : GaloisField p n) + B * (u : GaloisField p n)⁻¹))
    (fun x : {x : GaloisField p n // x ≠ 0} =>
      psiExt p n (A * x.1 + B * x.1⁻¹))
    (fun _ => rfl)

theorem Kext_eq_AB0_one
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) :
    Kext p n t =
      extensionKloostermanAB0 p n
        1 (algebraMap (ZMod p) (GaloisField p n) t) := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  unfold Kext extensionKloostermanAB0
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h0 : x = 0
  · simp [h0]
  · simp [h0]

theorem extensionKloostermanAB0_scaling
    (p n : ℕ) [Fact p.Prime]
    (c m : ZMod p) (hm : m ≠ 0) :
    extensionKloostermanAB0 p n
        (algebraMap (ZMod p) (GaloisField p n) m)
        (algebraMap (ZMod p) (GaloisField p n) m *
          algebraMap (ZMod p) (GaloisField p n) c) =
      extensionKloostermanAB0 p n
        1 (algebraMap (ZMod p) (GaloisField p n) (m ^ 2 * c)) := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  let M0 : GaloisField p n :=
    algebraMap (ZMod p) (GaloisField p n) m
  have hM0 : M0 ≠ 0 := by
    intro hzero
    apply hm
    apply FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p n)
    simpa [M0] using hzero
  let M : (GaloisField p n)ˣ := Units.mk0 M0 hM0
  unfold extensionKloostermanAB0
  refine Fintype.sum_equiv (Units.mulLeft M)
    (fun x : GaloisField p n =>
      if x = 0 then (0 : ℂ)
      else psiExt p n
        (algebraMap (ZMod p) (GaloisField p n) m * x +
          (algebraMap (ZMod p) (GaloisField p n) m *
            algebraMap (ZMod p) (GaloisField p n) c) * x⁻¹))
    (fun y : GaloisField p n =>
      if y = 0 then (0 : ℂ)
      else psiExt p n
        (1 * y +
          algebraMap (ZMod p) (GaloisField p n) (m ^ 2 * c) * y⁻¹)) ?_
  intro x
  by_cases hx : x = 0
  · subst x
    simp [M, M0]
  · have hMx : M0 * x ≠ 0 := mul_ne_zero hM0 hx
    simp only [if_neg hx]
    have hcoe : ((Units.mulLeft M) x : GaloisField p n) = M0 * x := by
      rfl
    rw [if_neg (by simpa [hcoe] using hMx)]
    apply congrArg (psiExt p n)
    change
      M0 * x +
          (M0 * algebraMap (ZMod p) (GaloisField p n) c) * x⁻¹ =
        1 * (M0 * x) +
          algebraMap (ZMod p) (GaloisField p n) (m ^ 2 * c) *
            (M0 * x)⁻¹
    rw [one_mul, map_mul, map_pow]
    exact scale_arg M0
      (algebraMap (ZMod p) (GaloisField p n) c) x hM0

theorem extensionKloostermanAB_scaling
    (p n : ℕ) [Fact p.Prime]
    (c m : ZMod p) (hm : m ≠ 0) :
    extensionKloostermanAB p n
        (algebraMap (ZMod p) (GaloisField p n) m)
        (algebraMap (ZMod p) (GaloisField p n) m *
          algebraMap (ZMod p) (GaloisField p n) c) =
      Kext p n (m ^ 2 * c) := by
  rw [extensionKloostermanAB_eq_AB0]
  rw [Kext_eq_AB0_one]
  exact extensionKloostermanAB0_scaling p n c m hm

theorem scalarTraceSum_eq_Kext_sq
    (p n : ℕ) [Fact p.Prime]
    (c m : ZMod p) (hm : m ≠ 0) :
    extensionKloostermanScalarSum p n
        (algebraMap (ZMod p) (GaloisField p n) c) m =
      Kext p n (m ^ 2 * c) := by
  rw [scalarTraceSum_eq_extensionKloostermanAB]
  exact extensionKloostermanAB_scaling p n c m hm

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.PointCountBridge =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# From point counts to spectral sums

Connects extension Kloosterman sums and the point-count discrepancy in Harcos (2015),
equation (3).
-/

namespace KloostermanWeil.Stepanov

open scoped BigOperators
open KloostermanWeil.Carlitz

theorem Kseq_eq_Kext_of_ne_zero
    (p n : ℕ) [Fact p.Prime] (t : ZMod p) (hn : n ≠ 0) :
    Kseq p t n = by
      letI : NeZero n := ⟨hn⟩
      exact Kext p n t := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rfl

theorem scalarTraceSum_zero
    (p n : ℕ) [Fact p.Prime] [NeZero n]
    (c : GaloisField p n) :
    extensionKloostermanScalarSum p n c 0 =
      ((p ^ n - 1 : ℕ) : ℂ) := by
  classical
  let := Fintype.ofFinite (GaloisField p n)
  unfold extensionKloostermanScalarSum
  simp only [map_add, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_inj]
  rw [Fintype.card_units]
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n (NeZero.ne n)
  rw [hcard]

theorem errorAggregate_eq_Kext_sum
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) (hn : n ≠ 0) :
    errorAggregate p n c =
      -1 +
      ∑ m : {m : ZMod p // m ≠ 0},
        (letI : NeZero n := ⟨hn⟩
         Kext p n (m.1 ^ 2 * c)) := by
  classical
  unfold errorAggregate
  apply congrArg (fun z : ℂ => -1 + z)
  apply Finset.sum_congr rfl
  intro m hm
  exact Kseq_eq_Kext_of_ne_zero p n (m.1 ^ 2 * c) hn

/-- Exact point-count bridge:
the specialized affine curve defect is literally the finite aggregate consumed
in the Stepanov argument. -/
theorem pointCountError_eq_errorAggregate
    (p n : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) (hn : n ≠ 0) :
    letI : NeZero n := ⟨hn⟩
    letI := Fintype.ofFinite (GaloisField p n)
    (((hyperellipticAffinePointFinset
        (kloostermanCurvePolynomial p n c)).card : ℕ) : ℂ) -
        (p ^ n : ℕ) =
      errorAggregate p n c := by
  classical
  let : NeZero n := ⟨hn⟩
  let := Fintype.ofFinite (GaloisField p n)
  have hcurve :=
    card_quadraticArtinCurve_eq_scalarSums
      p n hpodd hn
      (algebraMap (ZMod p) (GaloisField p n) c)
      (by
        intro hzero
        apply hc
        apply FaithfulSMul.algebraMap_injective
          (ZMod p) (GaloisField p n)
        simpa using hzero)
  have hcard :=
    card_quadraticArtinCurve_eq_hyperelliptic p n c
  have hsplit :
      (∑ m : ZMod p,
          extensionKloostermanScalarSum p n
            (algebraMap (ZMod p) (GaloisField p n) c) m) =
        ((p ^ n - 1 : ℕ) : ℂ) +
        ∑ m : {m : ZMod p // m ≠ 0},
          Kext p n (m.1 ^ 2 * c) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne
      (fun m : ZMod p =>
        extensionKloostermanScalarSum p n
          (algebraMap (ZMod p) (GaloisField p n) c) m) 0]
    rw [scalarTraceSum_zero]
    apply congrArg (fun z : ℂ => ((p ^ n - 1 : ℕ) : ℂ) + z)
    apply Finset.sum_congr rfl
    intro m hm
    exact scalarTraceSum_eq_Kext_sq p n c m.1 m.2
  have hcurveC :
      (((hyperellipticAffinePointFinset
          (kloostermanCurvePolynomial p n c)).card : ℕ) : ℂ) =
        ((p ^ n - 1 : ℕ) : ℂ) +
        ∑ m : {m : ZMod p // m ≠ 0},
          Kext p n (m.1 ^ 2 * c) := by
    rw [← hsplit]
    rw [← hcurve]
    exact_mod_cast hcard.symm
  rw [errorAggregate_eq_Kext_sum p n c hn]
  rw [hcurveC]
  have hp_pos : 0 < p ^ n :=
    pow_pos (show 0 < p from (show p.Prime from Fact.out).pos) _
  have hp1 : 1 ≤ p ^ n := by omega
  rw [Nat.cast_sub hp1]
  have hsum :
      (∑ m : {m : ZMod p // m ≠ 0},
          Kext p n (m.1 ^ 2 * c)) =
        ∑ m : {m : ZMod p // m ≠ 0},
          Kext p n (c * m.1 ^ 2) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [mul_comm]
  rw [hsum]
  push_cast
  ring

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.PowerSumSpectral =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Spectral estimates from power sums

Bounds spectral roots through Newton identities and Cauchy’s root bound, following
Harcos (2015), §3 and equations (2)–(3).
-/

namespace KloostermanWeil.Stepanov

open scoped BigOperators

open Finset

noncomputable section

theorem aeval_psum_complex {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (k : ℕ) :
    MvPolynomial.aeval z (MvPolynomial.psum ι ℂ k) = ∑ i, z i ^ k := by
  simp [MvPolynomial.psum]

theorem evaluated_newton_identity {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (k : ℕ) :
    (k : ℂ) * (Finset.univ.val.map z).esymm k =
      (-1 : ℂ) ^ (k + 1) *
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
          (-1 : ℂ) ^ a.1 * (Finset.univ.val.map z).esymm a.1 *
            ∑ i, z i ^ a.2 := by
  have h := congrArg (MvPolynomial.eval z)
    (MvPolynomial.mul_esymm_eq_sum ι ℂ k)
  simpa [MvPolynomial.esymm, MvPolynomial.psum,
    Finset.esymm_map_val] using h

theorem card_newton_antidiagonal (k : ℕ) :
    #{a ∈ Finset.HasAntidiagonal.antidiagonal k | a.1 < k} = k := by
  have heq : {a ∈ Finset.HasAntidiagonal.antidiagonal k | a.1 < k} =
      (Finset.HasAntidiagonal.antidiagonal k).erase (k, 0) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨ha, hak⟩
      exact ⟨by
        intro hae
        subst a
        simp at hak, ha⟩
    · rintro ⟨hane, ha⟩
      refine ⟨ha, ?_⟩
      have hasum : a.1 + a.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
      have hale : a.1 ≤ k := by omega
      exact lt_of_le_of_ne hale (by
        intro hae
        apply hane
        apply Prod.ext
        · exact hae
        · omega)
  rw [heq, Finset.card_erase_of_mem]
  · simp
  · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)

/-- Newton's identities bound every elementary symmetric function of the
powered family uniformly in the outer power. -/
theorem norm_esymm_power_le {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (C : ℝ) (hC : 1 ≤ C)
    (hpower : ∀ n : ℕ, 0 < n → ‖∑ i, z i ^ n‖ ≤ C)
    (N k : ℕ) (hN : 0 < N) :
    ‖(Finset.univ.val.map fun i => z i ^ N).esymm k‖ ≤ C ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases hk : k = 0
      · subst k
        rw [Finset.esymm_map_val]
        simp
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hnewton := evaluated_newton_identity (fun i => z i ^ N) k
      have hterm : ∀ a ∈ Finset.HasAntidiagonal.antidiagonal k, a.1 < k →
          ‖(-1 : ℂ) ^ a.1 *
              (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                ∑ i, (z i ^ N) ^ a.2‖ ≤ C ^ k := by
        intro a ha hak
        have hasum : a.1 + a.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
        have ha2 : 0 < a.2 := by omega
        have hpow : ‖∑ i, z i ^ (N * a.2)‖ ≤ C :=
          hpower (N * a.2) (Nat.mul_pos hN ha2)
        have hesymm := ih a.1 hak
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        rw [show (∑ i, (z i ^ N) ^ a.2) = ∑ i, z i ^ (N * a.2) by
          apply Finset.sum_congr rfl
          intro i _
          rw [← pow_mul]]
        calc
          ‖(Finset.univ.val.map fun i => z i ^ N).esymm a.1‖ *
              ‖∑ i, z i ^ (N * a.2)‖
              ≤ C ^ a.1 * C := mul_le_mul hesymm hpow (norm_nonneg _) (by positivity)
          _ = C ^ (a.1 + 1) := by rw [pow_succ]
          _ ≤ C ^ k := by
            exact pow_le_pow_right₀ hC (by omega)
      have hsum :
          ‖∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
              (-1 : ℂ) ^ a.1 *
                (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                  ∑ i, (z i ^ N) ^ a.2‖ ≤ k * C ^ k := by
        calc
          ‖∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
              (-1 : ℂ) ^ a.1 *
                (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                  ∑ i, (z i ^ N) ^ a.2‖
              ≤ ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
                  ‖(-1 : ℂ) ^ a.1 *
                    (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                      ∑ i, (z i ^ N) ^ a.2‖ := by
                exact norm_sum_le _ _
          _ ≤ ∑ _a ∈ Finset.HasAntidiagonal.antidiagonal k with _a.1 < k, C ^ k := by
                exact Finset.sum_le_sum fun a ha => hterm a
                  (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
          _ = k * C ^ k := by
                simp [card_newton_antidiagonal]
      have hleft :
          (k : ℝ) * ‖(Finset.univ.val.map fun i => z i ^ N).esymm k‖ ≤
            k * C ^ k := by
        calc
          (k : ℝ) * ‖(Finset.univ.val.map fun i => z i ^ N).esymm k‖ =
              ‖(k : ℂ) * (Finset.univ.val.map fun i => z i ^ N).esymm k‖ := by
                simp
          _ = ‖(-1 : ℂ) ^ (k + 1) *
                ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
                  (-1 : ℂ) ^ a.1 *
                    (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                      ∑ i, (z i ^ N) ^ a.2‖ := by rw [hnewton]
          _ = ‖∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
                  (-1 : ℂ) ^ a.1 *
                    (Finset.univ.val.map fun i => z i ^ N).esymm a.1 *
                      ∑ i, (z i ^ N) ^ a.2‖ := by simp
          _ ≤ k * C ^ k := hsum
      have hkreal : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
      nlinarith

/-- A finite complex family with uniformly bounded positive power sums lies
in the closed unit disk. -/
theorem norm_le_one_of_power_sums_bounded {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (C : ℝ) (hC : 1 ≤ C)
    (hpower : ∀ n : ℕ, 0 < n → ‖∑ i, z i ^ n‖ ≤ C)
    (i : ι) : ‖z i‖ ≤ 1 := by
  let d := Fintype.card ι
  have hCnonneg : 0 ≤ C := zero_le_one.trans hC
  have hpowered : ∀ N : ℕ, 0 < N → ‖z i‖ ^ N < C ^ d + 1 := by
    intro N hN
    let pN : Polynomial ℂ :=
      ∏ j : ι, (Polynomial.X - Polynomial.C (z j ^ N))
    have hpNmonic : pN.Monic := by
      simpa [pN] using
        Polynomial.monic_prod_X_sub_C (fun j => z j ^ N) Finset.univ
    have hpNne : pN ≠ 0 := hpNmonic.ne_zero
    have hpNdegree : pN.natDegree = d := by
      simpa [pN, d] using
        (Polynomial.natDegree_finsetProd_X_sub_C_eq_card
          (R := ℂ) Finset.univ (fun j : ι => z j ^ N))
    have hroot : pN.IsRoot (z i ^ N) := by
      rw [Polynomial.IsRoot.def]
      rw [show pN = ∏ j : ι,
        (Polynomial.X - Polynomial.C (z j ^ N)) by rfl]
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    have hcoeff : ∀ k ∈ Finset.range pN.natDegree,
        ‖pN.coeff k‖₊ ≤ ⟨C ^ d, pow_nonneg hCnonneg d⟩ := by
      intro k hk
      have hkd : k < d := by simpa [hpNdegree] using hk
      have hkcard : k ≤
          (Finset.univ.val.map fun j : ι => z j ^ N).card := by
        simpa using hkd.le
      have hvieta : pN.coeff k =
          (-1 : ℂ) ^ (Fintype.card ι - k) *
            (Finset.univ.val.map fun j => z j ^ N).esymm
              (Fintype.card ι - k) := by
        simpa [pN] using
          (Multiset.prod_X_sub_C_coeff
            (Finset.univ.val.map fun j => z j ^ N) hkcard)
      rw [hvieta]
      simp only [nnnorm_mul, nnnorm_pow, nnnorm_neg, nnnorm_one, one_pow, one_mul]
      exact_mod_cast (calc
          ‖(Finset.univ.val.map fun j => z j ^ N).esymm
                (Fintype.card ι - k)‖
              ≤ C ^ (Fintype.card ι - k) :=
                norm_esymm_power_le z C hC hpower N _ hN
          _ ≤ C ^ d := pow_le_pow_right₀ hC (by simp [d]))
    have hcauchy : pN.cauchyBound ≤
        1 + ⟨C ^ d, pow_nonneg hCnonneg d⟩ := by
      rw [Polynomial.cauchyBound, hpNmonic.leadingCoeff, nnnorm_one, div_one]
      simpa [add_comm] using add_le_add_right (Finset.sup_le hcoeff) 1
    have hrootBound := Polynomial.IsRoot.norm_lt_cauchyBound hpNne hroot
    have hnormpow : ‖z i ^ N‖₊ <
        1 + ⟨C ^ d, pow_nonneg hCnonneg d⟩ := hrootBound.trans_le hcauchy
    have hnormpowR :
        (‖z i ^ N‖₊ : ℝ) <
          ((1 + ⟨C ^ d, pow_nonneg hCnonneg d⟩ : NNReal) : ℝ) :=
      (NNReal.coe_lt_coe).2 hnormpow
    change ‖z i ^ N‖ < 1 + C ^ d at hnormpowR
    simpa [norm_pow, add_comm] using hnormpowR
  by_contra hi
  have hi1 : 1 < ‖z i‖ := lt_of_not_ge hi
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C ^ d + 1) hi1
  have hNpos : 0 < N := by
    by_contra hNzero
    have : N = 0 := Nat.eq_zero_of_not_pos hNzero
    subst N
    simp only [pow_zero] at hN
    nlinarith [pow_nonneg hCnonneg d]
  exact (hpowered N hNpos).asymm hN

/-- It is enough that the power-sum bound hold from one exponent onward. -/
theorem norm_le_one_of_power_sums_eventually {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (C : ℝ) (hC : 1 ≤ C) (n₀ : ℕ)
    (hpower : ∀ n : ℕ, n₀ ≤ n → ‖∑ i, z i ^ n‖ ≤ C)
    (i : ι) : ‖z i‖ ≤ 1 := by
  let K := n₀ + 1
  have hK : 0 < K := by simp [K]
  have hpowK : ‖z i ^ K‖ ≤ 1 :=
    norm_le_one_of_power_sums_bounded (fun j => z j ^ K) C hC (by
      intro n hn
      rw [show (∑ j, (z j ^ K) ^ n) = ∑ j, z j ^ (K * n) by
        apply Finset.sum_congr rfl
        intro j _
        rw [← pow_mul]]
      apply hpower
      have : K ≤ K * n := by
        nth_rewrite 1 [← mul_one K]
        exact Nat.mul_le_mul_left K hn
      exact n₀.le_succ.trans this) i
  rw [norm_pow] at hpowK
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hK.ne').mp hpowK

/-- Radius-scaled version of the eventual finite power-sum criterion. -/
theorem norm_le_radius_of_power_sums_eventually {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (r C : ℝ) (hr : 0 < r) (hC : 1 ≤ C) (n₀ : ℕ)
    (hpower : ∀ n : ℕ, n₀ ≤ n → ‖∑ i, z i ^ n‖ ≤ C * r ^ n)
    (i : ι) : ‖z i‖ ≤ r := by
  let w : ι → ℂ := fun j => z j / (r : ℂ)
  have hw : ‖w i‖ ≤ 1 := norm_le_one_of_power_sums_eventually w C hC n₀ (by
    intro n hn
    have hrpow : 0 < r ^ n := pow_pos hr n
    rw [show (∑ j, w j ^ n) = (∑ j, z j ^ n) / (r : ℂ) ^ n by
      simp only [w, div_pow, Finset.sum_div]]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact (div_le_iff₀ hrpow).2 (hpower n hn)) i
  rw [show w i = z i / (r : ℂ) by rfl, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr] at hw
  exact (div_le_one hr).mp hw

end

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.SpectralBound =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# From point counts to the spectral circle

Combines the Carlitz recurrence with Stepanov point-count estimates to bound the two
spectral roots; compare Harcos (2015), §3, equations (2)–(3).
-/

namespace KloostermanWeil.Stepanov

open scoped BigOperators
open KloostermanWeil.Carlitz

/-- Index the two spectral roots for each nonzero scalar in the base field. -/
abbrev CarlitzRootIndex (p : ℕ) :=
  {m : ZMod p // m ≠ 0} × Bool

/-- The selected spectral root for parameter `m²c`, squared and divided by `p`. -/
noncomputable def normalizedCarlitzSquaredRoot
    (p : ℕ) [Fact p.Prime] (c : ZMod p)
    (x : CarlitzRootIndex p) : ℂ :=
  let t := x.1.1 ^ 2 * c
  let root := if x.2 then carlitzAlpha p t else carlitzBeta p t
  root ^ 2 / (p : ℂ)

theorem natSqrt_even_primePower (p n : ℕ) :
    Nat.sqrt (p ^ (2 * n)) = p ^ n := by
  rw [show p ^ (2 * n) = (p ^ n) ^ 2 by
    rw [← pow_mul]
    congr 1
    omega]
  exact Nat.sqrt_eq' _

theorem eventually_kloostermanCurve_large
    (p : ℕ) [Fact p.Prime] :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      100 * (2 * p + 1) * (Nat.sqrt (p ^ (2 * n)) + 1) <
        p ^ (2 * n) := by
  have hp1 : 1 < p := (show p.Prime from Fact.out).one_lt
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (200 * (2 * p + 1)) hp1
  refine ⟨n₀, fun n hn => ?_⟩
  rw [natSqrt_even_primePower]
  have hpowmono : p ^ n₀ ≤ p ^ n := Nat.pow_le_pow_right
    (show 0 < p from (show p.Prime from Fact.out).pos) hn
  have hconst : 200 * (2 * p + 1) < p ^ n := hn₀.trans_le hpowmono
  have hpownz : 0 < p ^ n := pow_pos
    (show 0 < p from (show p.Prime from Fact.out).pos) n
  have hone : 1 ≤ p ^ n := hpownz
  calc
    100 * (2 * p + 1) * (p ^ n + 1)
        ≤ 200 * (2 * p + 1) * p ^ n := by nlinarith
    _ < p ^ n * p ^ n := Nat.mul_lt_mul_of_pos_right hconst hpownz
    _ = p ^ (2 * n) := by rw [← pow_add]; congr 1; omega

theorem sum_normalizedCarlitzSquaredRoot_pow
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) :
    ∑ x : CarlitzRootIndex p,
        normalizedCarlitzSquaredRoot p c x ^ n =
      (∑ m : {m : ZMod p // m ≠ 0},
        (carlitzAlpha p (m.1 ^ 2 * c) ^ (2 * n) +
          carlitzBeta p (m.1 ^ 2 * c) ^ (2 * n))) /
        (p : ℂ) ^ n := by
  rw [Fintype.sum_prod_type]
  simp only [normalizedCarlitzSquaredRoot, Fintype.sum_bool,
    if_pos, Bool.false_eq_true, ite_false, div_pow, ← pow_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  rw [add_div]

theorem rootPowerSum_eq_neg_errorAggregate_sub_one
    (p n : ℕ) [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0)
    (hn : n ≠ 0) :
    (∑ m : {m : ZMod p // m ≠ 0},
      (carlitzAlpha p (m.1 ^ 2 * c) ^ n +
        carlitzBeta p (m.1 ^ 2 * c) ^ n)) =
      - errorAggregate p n c - 1 := by
  rw [errorAggregate_eq_Kext_sum p n c hn]
  have hs :
      (∑ m : {m : ZMod p // m ≠ 0},
        (let : NeZero n := ⟨hn⟩
         Kext p n (m.1 ^ 2 * c))) =
      ∑ m : {m : ZMod p // m ≠ 0},
        -(carlitzAlpha p (m.1 ^ 2 * c) ^ n +
          carlitzBeta p (m.1 ^ 2 * c) ^ n) := by
    apply Finset.sum_congr rfl
    intro m hm
    have ht : m.1 ^ 2 * c ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 m.2) hc
    exact Kext_eq_neg_root_power_sum_pos p n ht hn
  rw [hs]
  rw [Finset.sum_neg_distrib]
  ring

theorem norm_natCast_sub_natCast_eq_intAbs (a b : ℕ) :
    ‖(a : ℂ) - (b : ℂ)‖ =
      ((|(a : ℤ) - (b : ℤ)| : ℤ) : ℝ) := by
  change ‖((a : ℤ) : ℂ) - ((b : ℤ) : ℂ)‖ = _
  rw [← Int.cast_sub, Complex.norm_intCast, ← Int.cast_abs]

theorem normalizedCarlitzSquaredRoot_powerSum_eventually
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ‖∑ x : CarlitzRootIndex p,
          normalizedCarlitzSquaredRoot p c x ^ n‖ ≤
        (160 * (2 * p + 1) + 2 : ℝ) := by
  obtain ⟨n₁, hn₁⟩ := eventually_kloostermanCurve_large p
  refine ⟨max n₁ 1, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < n := (le_max_right n₁ 1).trans hn
  have hlarge := hn₁ n hn1
  let := Fintype.ofFinite (GaloisField p (2 * n))
  have hcurve := kloostermanCurve_defect_high_extension
    p (2 * n) hpodd c hc (by omega) hlarge
  have hpoint := pointCountError_eq_errorAggregate
    p (2 * n) hpodd c hc (by omega)
  let q := p ^ (2 * n)
  let card := (hyperellipticAffinePointFinset
    (kloostermanCurvePolynomial p (2 * n) c)).card
  let S : ℂ := ∑ m : {m : ZMod p // m ≠ 0},
    (carlitzAlpha p (m.1 ^ 2 * c) ^ (2 * n) +
      carlitzBeta p (m.1 ^ 2 * c) ^ (2 * n))
  have hS : S = (q : ℂ) - (card : ℂ) - 1 := by
    have hroot :=
      rootPowerSum_eq_neg_errorAggregate_sub_one p (2 * n) c hc (by omega)
    dsimp [S, q, card] at hroot ⊢
    rw [← hpoint] at hroot
    linear_combination hroot
  have hcurve' : |(card : ℤ) - (q : ℤ)| <
      (80 * (2 * p + 1) * (p ^ n + 1) + 1 : ℕ) := by
    simpa [card, q, natSqrt_even_primePower] using hcurve
  have hcurveR : ((|(card : ℤ) - (q : ℤ)| : ℤ) : ℝ) <
      (80 * (2 * p + 1) * (p ^ n + 1) + 1 : ℕ) := by
    exact_mod_cast hcurve'
  rw [Int.cast_abs, Int.cast_sub] at hcurveR
  push_cast at hcurveR
  have hSnorm : ‖S‖ ≤
      (160 * (2 * p + 1) + 2 : ℝ) * p ^ n := by
    rw [hS]
    apply le_of_lt
    calc
      ‖(q : ℂ) - (card : ℂ) - 1‖
          ≤ ‖(q : ℂ) - (card : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ((|(q : ℤ) - (card : ℤ)| : ℤ) : ℝ) + 1 := by
        rw [norm_natCast_sub_natCast_eq_intAbs]
        simp
      _ = ((|(card : ℤ) - (q : ℤ)| : ℤ) : ℝ) + 1 := by
        rw [abs_sub_comm]
      _ < (80 * (2 * p + 1) * (p ^ n + 1) + 1 : ℕ) + 1 := by
        push_cast
        nlinarith [hcurveR]
      _ ≤ (160 * (2 * p + 1) + 2 : ℝ) * p ^ n := by
        have hpown : (1 : ℝ) ≤ p ^ n := by
          exact_mod_cast (show 1 ≤ p ^ n from
            Nat.one_le_pow n p (show 0 < p from
              (show p.Prime from Fact.out).pos))
        push_cast
        nlinarith
  rw [sum_normalizedCarlitzSquaredRoot_pow]
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have hpownpos : (0 : ℝ) < (p : ℝ) ^ n := by
    exact pow_pos (by exact_mod_cast
      (show 0 < p from (show p.Prime from Fact.out).pos)) n
  exact (div_le_iff₀ hpownpos).2 hSnorm

theorem normalizedCarlitzSquaredRoot_norm_le_one
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0) (x : CarlitzRootIndex p) :
    ‖normalizedCarlitzSquaredRoot p c x‖ ≤ 1 := by
  obtain ⟨n₀, hpower⟩ :=
    normalizedCarlitzSquaredRoot_powerSum_eventually p hpodd c hc
  apply norm_le_one_of_power_sums_eventually
    (normalizedCarlitzSquaredRoot p c)
    (160 * (2 * p + 1) + 2 : ℝ)
    (by
      have hp0 : (0 : ℝ) ≤ p := by positivity
      nlinarith)
    n₀ hpower x

theorem carlitzAlpha_norm_sq_le_prime
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0)
    (m : {m : ZMod p // m ≠ 0}) :
    ‖carlitzAlpha p (m.1 ^ 2 * c)‖ ^ 2 ≤ p := by
  have h := normalizedCarlitzSquaredRoot_norm_le_one
    p hpodd c hc (m, true)
  change ‖carlitzAlpha p (m.1 ^ 2 * c) ^ 2 / (p : ℂ)‖ ≤ 1 at h
  rw [norm_div, norm_pow, Complex.norm_natCast] at h
  exact (div_le_one (by exact_mod_cast
    (show 0 < p from (show p.Prime from Fact.out).pos))).mp h

theorem carlitzBeta_norm_sq_le_prime
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0)
    (m : {m : ZMod p // m ≠ 0}) :
    ‖carlitzBeta p (m.1 ^ 2 * c)‖ ^ 2 ≤ p := by
  have h := normalizedCarlitzSquaredRoot_norm_le_one
    p hpodd c hc (m, false)
  change ‖carlitzBeta p (m.1 ^ 2 * c) ^ 2 / (p : ℂ)‖ ≤ 1 at h
  rw [norm_div, norm_pow, Complex.norm_natCast] at h
  exact (div_le_one (by exact_mod_cast
    (show 0 < p from (show p.Prime from Fact.out).pos))).mp h

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.PrimeWeil =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# The prime Kloosterman bound

Combines the spectral and point-count arguments to prove Weil’s bound (1948),
following Harcos (2015), Theorem 1, for odd primes. The case `p=2` is proved
separately.
-/

namespace KloostermanWeil.Stepanov

open KloostermanWeil.Carlitz
open KloostermanWeil

theorem carlitzAlpha_norm_eq_sqrt_prime
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0)
    (m : {m : ZMod p // m ≠ 0}) :
    ‖carlitzAlpha p (m.1 ^ 2 * c)‖ = Real.sqrt p := by
  let A := carlitzAlpha p (m.1 ^ 2 * c)
  let B := carlitzBeta p (m.1 ^ 2 * c)
  have hAsq : ‖A‖ ^ 2 ≤ (p : ℝ) :=
    carlitzAlpha_norm_sq_le_prime p hpodd c hc m
  have hBsq : ‖B‖ ^ 2 ≤ (p : ℝ) :=
    carlitzBeta_norm_sq_le_prime p hpodd c hc m
  have hpR : (0 : ℝ) < p := by
    exact_mod_cast (show 0 < p from (show p.Prime from Fact.out).pos)
  have hsqrtSq : Real.sqrt (p : ℝ) ^ 2 = p :=
    Real.sq_sqrt hpR.le
  have hA : ‖A‖ ≤ Real.sqrt p :=
    (sq_le_sq₀ (norm_nonneg A) (Real.sqrt_nonneg _)).mp (by
      rw [hsqrtSq]
      exact hAsq)
  have hB : ‖B‖ ≤ Real.sqrt p :=
    (sq_le_sq₀ (norm_nonneg B) (Real.sqrt_nonneg _)).mp (by
      rw [hsqrtSq]
      exact hBsq)
  have ht : m.1 ^ 2 * c ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 m.2) hc
  have hAB : ‖A‖ * ‖B‖ = (p : ℝ) := by
    rw [← norm_mul]
    simpa [A, B] using congrArg norm
      (carlitzAlpha_mul_beta p ht)
  have hp_le : (p : ℝ) ≤ ‖A‖ * Real.sqrt p := by
    calc
      (p : ℝ) = ‖A‖ * ‖B‖ := hAB.symm
      _ ≤ ‖A‖ * Real.sqrt p :=
        mul_le_mul_of_nonneg_left hB (norm_nonneg A)
  have hsqrt_le : Real.sqrt p ≤ ‖A‖ := by
    have hmul :
        Real.sqrt p * Real.sqrt p ≤ ‖A‖ * Real.sqrt p := by
      rw [show Real.sqrt p * Real.sqrt p = (p : ℝ) by
        rw [← pow_two]
        exact hsqrtSq]
      exact hp_le
    exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.2 hpR)
  exact le_antisymm hA hsqrt_le

theorem carlitzBeta_norm_eq_sqrt_prime
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (c : ZMod p) (hc : c ≠ 0)
    (m : {m : ZMod p // m ≠ 0}) :
    ‖carlitzBeta p (m.1 ^ 2 * c)‖ = Real.sqrt p := by
  let A := carlitzAlpha p (m.1 ^ 2 * c)
  let B := carlitzBeta p (m.1 ^ 2 * c)
  have hA := carlitzAlpha_norm_eq_sqrt_prime p hpodd c hc m
  have ht : m.1 ^ 2 * c ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 m.2) hc
  have hAB : ‖A‖ * ‖B‖ = (p : ℝ) := by
    rw [← norm_mul]
    simpa [A, B] using congrArg norm
      (carlitzAlpha_mul_beta p ht)
  have hsqrtpos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 (by
    exact_mod_cast (show 0 < p from (show p.Prime from Fact.out).pos))
  rw [show ‖A‖ = Real.sqrt p by simpa [A] using hA] at hAB
  have hsqrtSq : Real.sqrt (p : ℝ) * Real.sqrt p = p := by
    rw [← pow_two]
    exact Real.sq_sqrt (by
      exact_mod_cast (show 0 ≤ p from Nat.zero_le p))
  apply (mul_left_cancel₀ hsqrtpos.ne')
  rw [hAB, hsqrtSq]

theorem oneParameterPrimeWeil_odd
    (p : ℕ) [Fact p.Prime] (hpodd : Odd p)
    (a : ZMod p) (ha : a ≠ 0) :
    ‖kloostermanSumPrime p a 1‖ ≤ 2 * Real.sqrt p := by
  let m : {m : ZMod p // m ≠ 0} := ⟨1, one_ne_zero⟩
  have hA := carlitzAlpha_norm_eq_sqrt_prime p hpodd a ha m
  have hB := carlitzBeta_norm_eq_sqrt_prime p hpodd a ha m
  have hadd := carlitzAlpha_add_beta p ha
  have hk : Kext p 1 a =
      -(carlitzAlpha p a + carlitzBeta p a) := by
    have hneg := congrArg Neg.neg hadd
    simpa using hneg.symm
  rw [← Kext_one_eq_kloostermanSumPrime]
  rw [hk]
  rw [norm_neg]
  calc
    ‖carlitzAlpha p a + carlitzBeta p a‖
        ≤ ‖carlitzAlpha p a‖ + ‖carlitzBeta p a‖ := norm_add_le _ _
    _ = 2 * Real.sqrt p := by
      have hsum :
          ‖carlitzAlpha p a‖ + ‖carlitzBeta p a‖ =
            Real.sqrt p + Real.sqrt p := by
        simpa [m] using congrArg₂ (fun x y : ℝ => x + y) hA hB
      rw [hsum]
      ring

theorem oneParameterPrimeWeil_two
    (a : ZMod 2) :
    ‖kloostermanSumPrime 2 a 1‖ ≤ 2 * Real.sqrt 2 := by
  unfold kloostermanSumPrime
  calc
    ‖∑ x : ZMod 2,
        if x = 0 then 0 else
          ZMod.stdAddChar (1 * x + a * x⁻¹)‖
        ≤ ∑ x : ZMod 2,
            ‖if x = 0 then (0 : ℂ) else
              ZMod.stdAddChar (1 * x + a * x⁻¹)‖ := norm_sum_le _ _
    _ ≤ ∑ _x : ZMod 2, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases h0 : x = 0
      · simp [h0]
      · simp [h0]
    _ = 2 := by norm_num [ZMod.card]
    _ ≤ 2 * Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_nonneg (2 : ℝ)]

/-- One-parameter prime Kloosterman–Weil bound, including characteristic two. -/
theorem oneParameterPrimeWeil_proved :
    OneParameterPrimeWeil := by
  intro p hp a ha
  rcases (show p.Prime from Fact.out).eq_two_or_odd' with rfl | hpodd
  · exact oneParameterPrimeWeil_two a
  · exact oneParameterPrimeWeil_odd p hpodd a ha

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Stepanov.PrimeWeilBridge =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# Prime-bound normalization

Transfers the proved prime estimate to the coefficient convention of Harcos (2015),
equation (1), and Weil’s classical statement.
-/

namespace KloostermanWeil.Stepanov

open KloostermanWeil

/-- Prime nondegenerate Weil bound proved using the Stepanov–Carlitz route. -/
theorem primeNondegenerateWeil_proved :
    PrimeNondegenerateWeil :=
  (primeNondegenerateWeil_iff_oneParameter).2
    oneParameterPrimeWeil_proved

/-- The classical Weil statement follows from the normalization equivalence. -/
theorem weil1948PrimeKloostermanBound_proved :
    Weil1948PrimeKloostermanBound :=
  (primeNondegenerateWeil_iff_weil1948).1
    primeNondegenerateWeil_proved

end KloostermanWeil.Stepanov

end

-- ===== KloostermanWeil: Weil.PrimeKloosterman =====
section
/-
Copyright (c) 2026 Charlie Dorsey (Raccoon Labs). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Dorsey
-/

/-!
Adapted from Charlie Dorsey’s Apache-2.0 Weil Bounds Toolkit for Lean Pool’s

# The public prime estimate

Exports Weil’s classical bound and the equivalent coefficient ordering used in Harcos
(2015), Theorem 1.
-/

namespace KloostermanWeil

/-- Prime nondegenerate Kloosterman–Weil bound via the Stepanov–Carlitz development. -/
theorem prime_bound : PrimeNondegenerateWeil :=
  KloostermanWeil.Stepanov.primeNondegenerateWeil_proved

/-- Conventional Weil (1948) coefficient order and normalization. -/
theorem weil1948_bound : Weil1948PrimeKloostermanBound :=
  primeNondegenerateWeil_iff_weil1948.mp prime_bound

end KloostermanWeil

end

-- ===== KloostermanWeil: Completion =====
section
namespace KloostermanWeil

theorem kloostermanSumPrime_le_two_sqrt_of_not_both_zero
    (hWeil : PrimeNondegenerateWeil)
    (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (hnot : a ≠ 0 ∨ b ≠ 0) :
    ‖kloostermanSumPrime p a b‖ ≤ 2 * Real.sqrt p := by
  have hp1 : (1 : ℝ) ≤ p := by
    exact_mod_cast (Fact.out : p.Prime).one_le
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt p := (Real.one_le_sqrt).2 hp1
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := hnot.resolve_left (by simp)
    rw [kloostermanSumPrime_zero_left p b hb]
    norm_num
    nlinarith
  · by_cases hb : b = 0
    · subst b
      rw [kloostermanSumPrime_zero_right p a ha]
      norm_num
      nlinarith
    · exact hWeil p a b ha hb
end KloostermanWeil
end
namespace Brennan

theorem afk_proved (p : ℕ) [Fact p.Prime] : AFK p := by
  intro a b hab
  exact KloostermanWeil.kloostermanSumPrime_le_two_sqrt_of_not_both_zero
    KloostermanWeil.prime_bound p b a hab.symm
end Brennan

end

/-! ## Local square exclusions and reciprocal prime sums -/

section

noncomputable section
open Finset
open scoped Classical
namespace Brennan.AS

/-!
For the small-prime sieve, the progression condition on one coordinate is
coprime to the prime currently tested. The weighted count therefore satisfies
an exact six-term identity. Apply it at 2 and then 3, and use a union bound
for the remaining primes. For 5, 7 and 11 we retain the condition imposed
at 2 when estimating losses.
-/

def wt (p x y : ℕ) : ℝ := trap p x * trap p y / p

lemma wt_nonneg (p x y : ℕ) : 0 ≤ wt p x y := by
  exact div_nonneg (mul_nonneg (le_max_left _ _) (le_max_left _ _)) (Nat.cast_nonneg _)

lemma wt_le (p x y : ℕ) : wt p x y ≤ 1 / (p:ℝ) := by
  have ht (z : ℕ) : trap p z ≤ 1 :=
    max_le zero_le_one (le_trans (min_le_right _ _) (min_le_left _ _))
  exact div_le_div_of_nonneg_right
    (mul_le_one₀ (ht x) (le_max_left _ _) (ht y)) (Nat.cast_nonneg _)

def mass (p : ℕ) (F : ℕ → ℕ → Prop) (d e : ℕ) : ℝ :=
  ∑ x ∈ Ico 1 p, if F x (invP p x) ∧ d ∣ x ∧ e ∣ invP p x
    then wt p x (invP p x) else 0

lemma base_mass (p d e : ℕ) : mass p (fun _ _ => True) d e = rect p d e := by
  simp only [mass, rect, wt, div_eq_mul_inv, sum_mul, ite_mul, zero_mul, true_and]

lemma mass_le (p : ℕ) (F : ℕ → ℕ → Prop) :
    mass p F 1 1 ≤ (((Ico 1 p).filter (fun x => F x (invP p x))).card:ℝ) / (p:ℝ) := by
  calc
    mass p F 1 1 ≤ ∑ x ∈ Ico 1 p, if F x (invP p x) then 1 / (p:ℝ) else 0 := by
      apply sum_le_sum
      intro x _
      by_cases h : F x (invP p x)
      · simpa only [h, one_dvd, true_and, if_true] using wt_le p x (invP p x)
      · simp [h]
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

lemma sq_dvd_mul {q x y : ℕ} (hq : q.Prime) :
    q^2 ∣ x*y ↔ q^2 ∣ x ∨ q^2 ∣ y ∨ (q ∣ x ∧ q ∣ y) := by
  rw [sq]
  constructor
  · intro h
    rcases hq.dvd_mul.mp ((Nat.dvd_mul_right q q).trans h) with hx|hy
    · obtain ⟨a,ha⟩ := hx
      rw [ha, mul_assoc, Nat.mul_dvd_mul_iff_left hq.pos] at h
      rcases hq.dvd_mul.mp h with h1|h2
      · exact .inl (ha.symm ▸ mul_dvd_mul (dvd_refl q) h1)
      · exact .inr (.inr ⟨⟨a,ha⟩, h2⟩)
    · obtain ⟨b,hb⟩ := hy
      rw [mul_comm x, hb, mul_assoc, Nat.mul_dvd_mul_iff_left hq.pos] at h
      rcases hq.dvd_mul.mp h with h1|h2
      · exact .inr (.inl (hb.symm ▸ mul_dvd_mul (dvd_refl q) h1))
      · exact .inr (.inr ⟨h2, ⟨b,hb⟩⟩)
  · rintro (h | h | ⟨h1,h2⟩)
    · exact h.trans (Nat.dvd_mul_right _ _)
    · exact h.trans (Nat.dvd_mul_left _ _)
    · exact mul_dvd_mul h1 h2

lemma cop_mul {q d u : ℕ} (h : q.Coprime d) :
    q*d ∣ u ↔ q ∣ u ∧ d ∣ u :=
  ⟨fun m => ⟨(Nat.dvd_mul_right _ _).trans m, (Nat.dvd_mul_left _ _).trans m⟩,
    fun ⟨h₁,h₂⟩ => h.mul_dvd_of_dvd_of_dvd h₁ h₂⟩

lemma split_sq (q x : ℕ) :
    (q^2 ∣ x ∧ q ∣ x) ∨ (¬ q^2 ∣ x ∧ q ∣ x) ∨ (¬ q^2 ∣ x ∧ ¬ q ∣ x) := by
  by_cases h : q^2 ∣ x
  · rw [sq] at *
    exact .inl ⟨h, (Nat.dvd_mul_right _ _).trans h⟩
  · rcases em (q ∣ x) with h'|h'
    · exact .inr (.inl ⟨h,h'⟩)
    · exact .inr (.inr ⟨h,h'⟩)

lemma local_count {q x y : ℕ} (hq : q.Prime) (t : ℝ) :
    (if ¬ q^2 ∣ x*y then t else 0) =
      t - (if q^2 ∣ x then t else 0) - (if q^2 ∣ y then t else 0)
      - (if q ∣ x ∧ q ∣ y then t else 0)
      + (if q^2 ∣ x ∧ q ∣ y then t else 0)
      + (if q ∣ x ∧ q^2 ∣ y then t else 0) := by
  simp only [sq_dvd_mul hq]
  rcases split_sq q x with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    rcases split_sq q y with ⟨c,d⟩|⟨c,d⟩|⟨c,d⟩ <;>
    simp [a,b,c,d]

/-- Exact update of the weighted mass when excluding multiples of a prime square. -/
lemma local_mass (p : ℕ) (F : ℕ → ℕ → Prop) {q d e : ℕ} (hq : q.Prime)
    (hd : q.Coprime d) (he : q.Coprime e) :
    mass p (fun x y => F x y ∧ ¬ q^2 ∣ x*y) d e =
      mass p F d e - mass p F (q^2*d) e - mass p F d (q^2*e)
      - mass p F (q*d) (q*e) + mass p F (q^2*d) (q*e)
      + mass p F (q*d) (q^2*e) := by
  simp only [mass, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  simp only [cop_mul hd, cop_mul he, cop_mul (hd.pow_left 2), cop_mul (he.pow_left 2)]
  by_cases hF : F x (invP p x)
  · by_cases h₁ : d ∣ x
    · by_cases h₂ : e ∣ invP p x
      · simpa only [hF, h₁, h₂, and_true, true_and, if_true] using
          local_count (x:=x) (y:=invP p x) hq (wt p x (invP p x))
      · simp [h₂]
    · simp [h₁]
  · simp [hF]

def loss (p : ℕ) (G : ℕ → ℕ → Prop) (q : ℕ) : ℝ :=
  mass p G (q^2) 1 + mass p G 1 (q^2) + mass p G q q

lemma step_upper (p : ℕ) (F G : ℕ → ℕ → Prop) {q : ℕ} (hq : q.Prime)
    (hfg : ∀ x y, F x y → G x y) :
    mass p F 1 1 ≤ mass p (fun x y => F x y ∧ ¬ q^2 ∣ x*y) 1 1 + loss p G q := by
  simp only [loss, mass, one_dvd, and_true, true_and, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have h := wt_nonneg p x (invP p x)
  by_cases hF : F x (invP p x)
  · simp only [hF, hfg _ _ hF, true_and, if_true]
    by_cases bad : q^2 ∣ x * invP p x
    · rw [if_neg (not_not.mpr bad)]
      rcases (sq_dvd_mul hq).mp bad with b|b|b <;> rw [if_pos b] <;>
        split_ifs <;> linarith only [h]
    · rw [if_pos bad]
      split_ifs <;> linarith only [h]
  · simp only [hF, false_and, if_false]
    split_ifs <;> linarith only [h]

/-- The loss when removing primes from a set is at most the sum of
the individual losses computed with any weaker auxiliary predicate. -/
lemma union_upper (p : ℕ) (F G : ℕ → ℕ → Prop) (s : Finset ℕ)
    (hs : ∀ q ∈ s, Nat.Prime q) (hfg : ∀ x y, F x y → G x y) :
    mass p F 1 1 ≤ mass p (fun x y => F x y ∧ ∀ q ∈ s, ¬ q^2 ∣ x*y) 1 1 +
      ∑ q ∈ s, loss p G q := by
  induction s using Finset.induction_on generalizing F with
  | empty => simp
  | @insert q s hn ih =>
    rw [sum_insert hn]
    have h₁ := step_upper p F G (hs q (mem_insert_self _ _)) hfg
    have h₂ := ih (fun x y => F x y ∧ ¬ q^2 ∣ x*y)
      (fun r hr => hs r (mem_insert_of_mem hr)) (fun x y hxy => hfg x y hxy.1)
    simp only [Finset.forall_mem_insert, and_assoc] at h₂ ⊢
    exact h₁.trans ((add_le_add_left h₂ _).trans_eq (by ac_rfl))

def err : ℝ := 18.1 / 34816
def beginAt (p : ℕ) : Prop :=
  ∀ d e : ℕ, 1 ≤ d → d ≤ 2209 → 1 ≤ e → e ≤ 2209 →
    |mass p (fun _ _ => True) d e - 0.81 / ((d:ℝ)*e)| ≤ err

lemma beginAt_of_rect {p : ℕ} (h : 1212153856 ≤ p)
    (rectEst : ∀ d e : ℕ, 1 ≤ d → d ≤ 2209 → 1 ≤ e → e ≤ 2209 →
      |rect p d e - 0.81 / ((d:ℝ)*e)| ≤ 18.1 / Real.sqrt p) : beginAt p := by
  have hroot : 34816 ≤ Real.sqrt p := by
    apply Real.le_sqrt_of_sq_le
    have hh : (1212153856:ℝ) ≤ (p:ℝ) := by exact_mod_cast h
    norm_num at hh ⊢
    exact hh
  intro d e hd hd' he he'
  rw [base_mass]
  exact (rectEst d e hd hd' he he').trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hroot)

def byTwo (x y : ℕ) : Prop := True ∧ ¬ (2:ℕ)^2 ∣ x*y

def bySix (x y : ℕ) : Prop := byTwo x y ∧ ¬ (3:ℕ)^2 ∣ x*y

/-- Six rectangles suffice for a local condition at 2 inside odd progressions. -/
lemma at_two {p : ℕ} (h : beginAt p) (d e : ℕ)
    (hd : 1 ≤ d) (hd' : d ≤ 121) (he : 1 ≤ e) (he' : e ≤ 121)
    (cd : Nat.Coprime 2 d) (ce : Nat.Coprime 2 e) :
    |mass p byTwo d e - 0.405 / ((d:ℝ)*e)| ≤ 6 * err := by
  have h₁ := h d e hd (by omega) he (by omega)
  have h₂ := h (2^2*d) e (by omega) (by omega) he (by omega)
  have h₃ := h d (2^2*e) hd (by omega) (by omega) (by omega)
  have h₄ := h (2*d) (2*e) (by omega) (by omega) (by omega) (by omega)
  have h₅ := h (2^2*d) (2*e) (by omega) (by omega) (by omega) (by omega)
  have h₆ := h (2*d) (2^2*e) (by omega) (by omega) (by omega) (by omega)
  change |mass p (fun x y => True ∧ ¬ (2:ℕ)^2 ∣ x*y) d e - _| ≤ _
  rw [local_mass p _ Nat.prime_two cd ce]
  simp only [abs_le, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_mul_inv, mul_inv_rev] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  constructor <;> linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

/-- The 36 rectangles for 2 and 3 have total main term 3/10. -/
lemma at_six {p : ℕ} (h : beginAt p) :
    0.3 - 36 * err ≤ mass p bySix 1 1 := by
  have h₁ := at_two h 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ := at_two h 9 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₃ := at_two h 1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₄ := at_two h 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₅ := at_two h 9 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₆ := at_two h 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change _ ≤ mass p (fun x y => byTwo x y ∧ ¬ (3:ℕ)^2 ∣ x*y) 1 1
  rw [local_mass p _ Nat.prime_three (by decide) (by decide)]
  norm_num [abs_le] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

def first : Finset ℕ := {5, 7, 11}
def last : Finset ℕ := {13, 17, 19, 23, 29, 31, 37, 41, 43, 47}

lemma first_ok : ∀ q ∈ first, Nat.Prime q ∧ 1 ≤ q ∧ q ≤ 11 ∧ Nat.Coprime 2 q := by
  decide

lemma last_ok : ∀ q ∈ last, Nat.Prime q ∧ 1 ≤ q ∧ q ≤ 47 := by
  decide

lemma primes_eq : Nat.primesLE 47 = insert 2 (insert 3 (first ∪ last)) := by
  decide

/-- Three primes, with three terms each on the already sifted set. -/
lemma first_loss {p : ℕ} (h : beginAt p) :
    ∑ q ∈ first, loss p byTwo q ≤ 0.111511 := by
  calc
    _ ≤ ∑ q ∈ first, (1.215 / (q:ℝ)^2 + 18 * err) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨_,lo,hi,co⟩ := first_ok q hq
      have b1 := one_le_pow₀ lo (n:=2)
      have b2 : q^2 ≤ 121 := Nat.pow_le_pow_left hi 2
      have h₁ := at_two h (q^2) 1 b1 b2 le_rfl (by decide) (co.pow_right 2) (by decide)
      have h₂ := at_two h 1 (q^2) le_rfl (by decide) b1 b2 (by decide) (co.pow_right 2)
      have h₃ := at_two h q q lo (by omega) lo (by omega) co co
      simp only [loss, abs_le, Nat.cast_pow, Nat.cast_one, one_mul, mul_one,
        div_eq_mul_inv, ← sq] at h₁ h₂ h₃ ⊢
      linarith only [h₁,h₂,h₃]
    _ ≤ _ := by norm_num [first, Finset.sum_insert, err]

/-- The final ten primes each cost three rectangle estimates. -/
lemma last_loss {p : ℕ} (h : beginAt p) :
    ∑ q ∈ last, loss p (fun _ _ => True) q ≤ 0.060762 := by
  calc
    _ ≤ ∑ q ∈ last, (2.43 / (q:ℝ)^2 + 3 * err) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨_,lo,hi⟩ := last_ok q hq
      have b1 := one_le_pow₀ lo (n:=2)
      have b2 : q^2 ≤ 2209 := Nat.pow_le_pow_left hi 2
      have h₁ := h (q^2) 1 b1 b2 le_rfl (by decide)
      have h₂ := h 1 (q^2) le_rfl (by decide) b1 b2
      have h₃ := h q q lo (by omega) lo (by omega)
      simp only [loss, abs_le, Nat.cast_pow, Nat.cast_one, one_mul, mul_one,
        div_eq_mul_inv, ← sq] at h₁ h₂ h₃ ⊢
      linarith only [h₁,h₂,h₃]
    _ ≤ _ := by norm_num [last, Finset.sum_insert, err]

lemma sieve_bound {p : ℕ} (h : beginAt p) :
    0.1089 ≤ mass p (fun x y => ∀ q ∈ Nat.primesLE 47, ¬ q^2 ∣ x*y) 1 1 := by
  have h₁ := union_upper p bySix byTwo first
    (fun q hq => (first_ok q hq).1) (fun x y hxy => hxy.1)
  have h₂ := union_upper p (fun x y => bySix x y ∧ ∀ q ∈ first, ¬ q^2 ∣ x*y)
    (fun _ _ => True) last (fun q hq => (last_ok q hq).1) (fun _ _ _ => trivial)
  have h₃ : 0.281284 ≤ mass p bySix 1 1 := le_trans (by norm_num [err]) (at_six h)
  have h₄ := first_loss h
  have h₅ := last_loss h
  simp only [primes_eq, Finset.forall_mem_insert, Finset.forall_mem_union, bySix, byTwo,
    true_and, and_assoc] at h₁ h₂ h₃ h₄ h₅ ⊢
  have hsum := h₃.trans (h₁.trans (add_le_add (h₂.trans (add_le_add le_rfl h₅)) h₄))
  exact le_trans (by norm_num) (sub_le_iff_le_add.mpr (sub_le_iff_le_add.mpr hsum))

end Brennan.AS

namespace Brennan

/-- Lower bound for the number of inverse pairs surviving the small-prime sieve,
divided by the modulus. -/
theorem as_sieve {p : ℕ} (_hp : p.Prime) (h : 1212153856 ≤ p)
    (rectEst : ∀ d e : ℕ, 1 ≤ d → d ≤ 2209 → 1 ≤ e → e ≤ 2209 →
      |rect p d e - 0.81 / ((d:ℝ)*e)| ≤ 18.1 / Real.sqrt p) :
    0.1089 ≤ (((Finset.Ico 1 p).filter (fun x => ∀ q ∈ Nat.primesLE 47,
      ¬ q^2 ∣ x * invP p x)).card : ℝ) / (p:ℝ) :=
  by
    refine (AS.sieve_bound (AS.beginAt_of_rect h rectEst)).trans ?_
    refine (AS.mass_le p (fun x y => ∀ q ∈ Nat.primesLE 47, ¬ q^2 ∣ x*y)).trans_eq ?_
    congr 3
    ext x
    simp

end Brennan
end

noncomputable section
open Finset
namespace Brennan.AS

/-!
For primes in [a,b) we can sum over the larger set of integers in the
same interval coprime to k! for any k<a. Each summand 1/q² is rounded up
to a multiple of 10⁻¹² before adding. After 42000, telescoping over all
integers suffices.
-/
def fee (q : ℕ) : ℕ := 1000000000000 / (q^2) + 1

def total (f : ℕ → ℕ) (u a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f u a k + if Nat.gcd (a+k) u == 1 then f (a+k) else 0

def blocks (f : ℕ → ℕ) (u a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => blocks f u a k + total f u (a+k*1000) 1000

lemma total_spec (f : ℕ → ℕ) (u a k : ℕ) :
    ∑ q ∈ Ico a (a+k), (if Nat.gcd q u == 1 then f q else 0) = total f u a k := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [Nat.add_succ, sum_Ico_succ_top (by omega), ih, total]

lemma blocks_spec (f : ℕ → ℕ) (u a k : ℕ) :
    ∑ q ∈ Ico a (a+k*1000), (if Nat.gcd q u == 1 then f q else 0) = blocks f u a k := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc,
      ← sum_Ico_consecutive _ (Nat.le_add_right a (k*1000)) (Nat.le_add_right _ 1000),
      ih, total_spec, blocks]

lemma gcd_factorial {q k : ℕ} (hp : q.Prime) (h : k < q) :
    Nat.gcd q (Nat.factorial k) = 1 := by
  apply Nat.coprime_iff_gcd_eq_one.mp
  apply hp.coprime_iff_not_dvd.mpr
  induction k with
  | zero => simpa using hp.not_dvd_one
  | succ k ih =>
    rw [Nat.factorial_succ]
    exact hp.not_dvd_mul (fun d => h.not_ge (Nat.le_of_dvd (Nat.succ_pos k) d))
      (ih (by omega))

lemma total_upper (f : ℕ → ℕ) {s : Finset ℕ} {a b k : ℕ} (hk : k < a)
    (hs : ∀ q ∈ s, Nat.Prime q ∧ a ≤ q ∧ q < b) :
    ∑ q ∈ s, f q ≤ ∑ q ∈ Ico a b, if Nat.gcd q (Nat.factorial k) == 1 then f q else 0 := by
  rw [← sum_filter]
  apply sum_le_sum_of_subset
  intro q hq
  obtain ⟨pr, h₁, h₂⟩ := hs q hq
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁,h₂⟩, beq_iff_eq.mpr (gcd_factorial pr (hk.trans_le h₁))⟩

lemma sum_scaled {s : Finset ℕ} {b : ℕ} (hs : ∀ q ∈ s, Nat.Prime q)
    (hb : ∑ q ∈ s, fee q ≤ b) :
    ∑ q ∈ s, 1 / (q:ℝ)^2 ≤ (b:ℝ) / 1000000000000 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 1000000000000)).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ q ∈ s, (fee q:ℝ) := by
      apply sum_le_sum
      intro q hq
      have hq' := (hs q hq).pos
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ 1000000000000 (by positivity : 0 < q^2)).le
    _ ≤ _ := by exact_mod_cast hb

lemma low_bounds {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q ∧ 53 ≤ q ∧ q < 200) :
    s.card ≤ 31 ∧ ∑ q ∈ s, 1 / (q:ℝ)^2 ≤ 0.00313 := by
  have h (f : ℕ → ℕ) :
      ∑ q ∈ s, f q ≤ total f (Nat.factorial 47) 53 147 := by
    rw [← total_spec]
    exact total_upper f (by decide) hs
  constructor
  · have hc : total (fun _ => 1) (Nat.factorial 47) 53 147 = 31 := by decide +kernel
    simpa using (h (fun _ => 1)).trans_eq hc
  · have hf : total fee (Nat.factorial 47) 53 147 = 3129539638 := by decide +kernel
    exact (sum_scaled (fun q hq => (hs q hq).1) ((h fee).trans_eq hf)).trans (by norm_num)

lemma mid_bounds {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q ∧ 200 ≤ q ∧ q < 1000) :
    s.card ≤ 122 ∧ ∑ q ∈ s, 1 / (q:ℝ)^2 ≤ 0.000621 := by
  have h (f : ℕ → ℕ) :
      ∑ q ∈ s, f q ≤ total f (Nat.factorial 47) 200 800 := by
    rw [← total_spec]
    exact total_upper f (by decide) hs
  constructor
  · have hc : total (fun _ => 1) (Nat.factorial 47) 200 800 = 122 := by decide +kernel
    simpa using (h (fun _ => 1)).trans_eq hc
  · have hf : total fee (Nat.factorial 47) 200 800 = 620829892 := by decide +kernel
    exact (sum_scaled (fun q hq => (hs q hq).1) ((h fee).trans_eq hf)).trans (by norm_num)

lemma telescope_step (x : ℝ) (hx : 0 < x) :
    1 / (x + 1)^2 ≤ 1 / x - 1 / (x + 1) := by
  field_simp
  linarith

lemma tail_ico (k : ℕ) :
    ∑ q ∈ Ico 42000 (42000+k), 1 / (q:ℝ)^2 ≤ 1 / 41999 - 1 / (41999 + (k:ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, sum_Ico_succ_top (by omega)]
    have hs : 1 / ((↑(42000 + k : ℕ) : ℝ)^2) ≤
        1 / (41999 + (k:ℝ)) - 1 / (41999 + (↑(k+1 : ℕ) : ℝ)) := by
      have ht := telescope_step (41999 + (k:ℝ)) (by positivity)
      push_cast
      convert ht using 2 <;> ring
    exact (add_le_add ih hs).trans_eq (by ring)

lemma tail_rough {s : Finset ℕ} (hs : ∀ q ∈ s, 42000 ≤ q) :
    ∑ q ∈ s, 1 / (q:ℝ)^2 ≤ 1 / 41999 := by
  have hsub : s ⊆ Ico 42000 (42000 + s.sup id) := by
    intro q hq
    have hsq : q ≤ s.sup id := Finset.le_sup (f:=id) hq
    exact mem_Ico.mpr ⟨hs q hq, by omega⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans
    ((tail_ico _).trans (sub_le_self _ (by positivity)))

lemma blocks_fee : blocks fee (Nat.factorial 205) 1000 41 = 124938867 := by
  decide +kernel

lemma high_bounds {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q ∧ 1000 ≤ q) :
    ∑ q ∈ s, 1 / (q:ℝ)^2 ≤ 0.00015 := by
  let s₁ := s.filter (fun q => q < 42000)
  let s₂ := s.filter (fun q => ¬ q < 42000)
  have hv : ∀ q ∈ s₁, Nat.Prime q ∧ 1000 ≤ q ∧ q < 42000 := by
    intro q hq
    obtain ⟨hm,hq'⟩ := mem_filter.mp hq
    exact ⟨(hs q hm).1, (hs q hm).2, hq'⟩
  have ht : ∑ q ∈ s₁, fee q ≤ 124938867 := by
    rw [← blocks_fee, ← blocks_spec]
    exact total_upper fee (by decide) hv
  have h₁ := sum_scaled (fun q hq => (hv q hq).1) ht
  have h₂ := tail_rough (s:=s₂) (fun _ hq => le_of_not_gt (mem_filter.mp hq).2)
  rw [← sum_filter_add_sum_filter_not s (fun q => q < 42000)]
  exact (add_le_add h₁ h₂).trans (by norm_num)

lemma combined_bounds {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q ∧ 53 ≤ q) :
    ∑ q ∈ s, 1 / (q:ℝ)^2 ≤ 0.00391 := by
  let u := s.filter (fun q => q < 1000)
  let v := s.filter (fun q => ¬q < 1000)
  have hv := high_bounds (s:=v) (by
    intro q hq
    obtain ⟨hm,h'⟩ := mem_filter.mp hq
    exact ⟨(hs q hm).1, le_of_not_gt h'⟩)
  have hl := (low_bounds (s:=u.filter (fun q => q < 200)) (by
    intro q hq
    obtain ⟨hm,h'⟩ := mem_filter.mp hq
    have hb := hs q (mem_filter.mp hm).1
    exact ⟨hb.1,hb.2,h'⟩)).2
  have hm := (mid_bounds (s:=u.filter (fun q => ¬q < 200)) (by
    intro q hq
    obtain ⟨hm,h'⟩ := mem_filter.mp hq
    obtain ⟨hs',hs''⟩ := mem_filter.mp hm
    exact ⟨(hs q hs').1,le_of_not_gt h',hs''⟩)).2
  rw [← sum_filter_add_sum_filter_not s (fun q => q < 1000)]
  change (∑ q ∈ u, 1 / (q:ℝ)^2) + _ ≤ _
  rw [← sum_filter_add_sum_filter_not u (fun q => q < 200)]
  exact (add_le_add (add_le_add hl hm) hv).trans (by norm_num)

end Brennan.AS

namespace Brennan

theorem as_prime_tail (n : ℕ) :
    (∑ q ∈ (Nat.primesLE n).filter (fun q => 1000 ≤ q),
      1 / (q:ℝ)^2) ≤ 0.00015 := by
  apply AS.high_bounds
  intro q hq
  obtain ⟨hm,h⟩ := mem_filter.mp hq
  exact ⟨(Nat.mem_primesLE.mp hm).2,h⟩

end Brennan
end

noncomputable section
open Finset
namespace Brennan.AS

lemma shared_sum {p : ℕ} {s : Finset ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : 1212153856 ≤ p)
    (hest : ∀ q ∈ s, (shared p q:ℝ) / p ≤
      (1+δ)^2 / (q:ℝ)^2 + 2*(1+1/δ) / Real.sqrt p)
    {A B : ℝ} (ha : ∑ q ∈ s, 1 / (q:ℝ)^2 ≤ A) (hb : (s.card:ℝ) ≤ B) :
    ∑ q ∈ s, (shared p q:ℝ) / p ≤ (1+δ)^2*A + B*(2*(1+1/δ)/34816) := by
  have hroot : 34816 ≤ Real.sqrt p := by
    apply Real.le_sqrt_of_sq_le
    have hh : (1212153856:ℝ) ≤ (p:ℝ) := by exact_mod_cast h
    norm_num at hh ⊢
    exact hh
  calc
    _ ≤ ∑ q ∈ s, ((1+δ)^2 * (1/(q:ℝ)^2) + 2*(1+1/δ)/34816) := by
      apply sum_le_sum
      intro q hq
      refine (hest q hq).trans (add_le_add ?_ ?_)
      · rw [← mul_div_assoc, mul_one]
      · exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hroot
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
        (mul_le_mul_of_nonneg_right hb (by positivity))

end Brennan.AS

namespace Brennan

theorem as_shared_small {p : ℕ} (h : 1212153856 ≤ p)
    (sharedEst : ∀ q : ℕ, 53 ≤ q → q < p → ∀ δ : ℝ, 0 < δ → δ ≤ 4 →
      (shared p q:ℝ) / p ≤ (1+δ)^2 / (q:ℝ)^2 + 2*(1+1/δ) / Real.sqrt p) :
    (∑ q ∈ (Nat.primesLE 997).filter (fun q => 53 ≤ q),
       (shared p q:ℝ) / p) ≤ 0.028 := by
  let s := (Nat.primesLE 997).filter (fun q => 53 ≤ q)
  let u := s.filter (fun q => q < 200)
  let v := s.filter (fun q => ¬ q < 200)
  have hs : ∀ q ∈ s, Nat.Prime q ∧ 53 ≤ q ∧ q < 1000 := by
    intro q hq
    obtain ⟨hm,lo⟩ := mem_filter.mp hq
    obtain ⟨hi,pr⟩ := Nat.mem_primesLE.mp hm
    exact ⟨pr,lo,by omega⟩
  have hu : ∀ q ∈ u, Nat.Prime q ∧ 53 ≤ q ∧ q < 200 := by
    intro q hq
    obtain ⟨hm,hi⟩ := mem_filter.mp hq
    exact ⟨(hs q hm).1,(hs q hm).2.1,hi⟩
  have hv : ∀ q ∈ v, Nat.Prime q ∧ 200 ≤ q ∧ q < 1000 := by
    intro q hq
    obtain ⟨hm,lo⟩ := mem_filter.mp hq
    exact ⟨(hs q hm).1,le_of_not_gt lo,(hs q hm).2.2⟩
  obtain ⟨cul,sul⟩ := AS.low_bounds hu
  obtain ⟨cvl,svl⟩ := AS.mid_bounds hv
  have h₁ := AS.shared_sum (δ:=0.45) (by norm_num) h (s:=u)
    (fun q hq => sharedEst q (hu q hq).2.1
      (by have := (hu q hq).2.2; omega) _ (by norm_num) (by norm_num))
    sul (by exact_mod_cast cul : (u.card:ℝ) ≤ 31)
  have h₂ := AS.shared_sum (δ:=1.5) (by norm_num) h (s:=v)
    (fun q hq => sharedEst q (by have := (hv q hq).2.1; omega)
      (by have := (hv q hq).2.2; omega) _ (by norm_num) (by norm_num))
    svl (by exact_mod_cast cvl : (v.card:ℝ) ≤ 122)
  change ∑ q ∈ s, (shared p q:ℝ) / p ≤ _
  rw [← sum_filter_add_sum_filter_not s (fun q => q < 200)]
  exact (add_le_add h₁ h₂).trans (by norm_num)

open scoped Classical in
theorem as_square_loss_subset {p : ℕ} (hp : p.Prime) {s : Finset ℕ}
    (hs : s ⊆ Finset.Ico 1 p)
    (hw : ∀ x ∈ s, ∃ q : ℕ, q.Prime ∧ 53 ≤ q ∧ q^2 ∣ x) :
    (s.card:ℝ) / p ≤ 0.00391 := by
  let qs := (Nat.primesLE p).filter (fun q => 53 ≤ q)
  let M (q : ℕ) := (Icc 1 (p / q^2)).image (fun m => m*q^2)
  have hsub : s ⊆ qs.biUnion M := by
    intro x hx
    obtain ⟨xlo,xhi⟩ := mem_Ico.mp (hs hx)
    obtain ⟨q,pr,lo,hd⟩ := hw x hx
    have hq : q ≤ p := (Nat.le_pow (by decide : 0 < 2)).trans
      ((Nat.le_of_dvd xlo hd).trans xhi.le)
    have hxq : q^2 ≤ x := Nat.le_of_dvd xlo hd
    refine mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hq,pr⟩,lo⟩,?_⟩
    exact mem_image.mpr ⟨x/q^2, mem_Icc.mpr
      ⟨Nat.div_pos hxq (by positivity), Nat.div_le_div_right xhi.le⟩,
      Nat.div_mul_cancel hd⟩
  have hc : s.card ≤ ∑ q ∈ qs, p / q^2 := by
    refine ((card_le_card hsub).trans card_biUnion_le).trans (sum_le_sum ?_)
    intro q _
    exact card_image_le.trans (by simp [Nat.card_Icc])
  have hqs : ∀ q ∈ qs, Nat.Prime q ∧ 53 ≤ q := by
    intro q hq
    obtain ⟨hm,hq'⟩ := mem_filter.mp hq
    exact ⟨(Nat.mem_primesLE.mp hm).2,hq'⟩
  have hreal : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  calc
    _ ≤ (∑ q ∈ qs, (↑(p / q^2 : ℕ):ℝ)) / p := by
      apply div_le_div_of_nonneg_right _ hreal.le
      exact_mod_cast hc
    _ = ∑ q ∈ qs, (↑(p / q^2 : ℕ):ℝ) / p := by simp only [div_eq_mul_inv, sum_mul]
    _ ≤ ∑ q ∈ qs, 1 / (q:ℝ)^2 := by
      apply sum_le_sum
      intro q hq
      have hpos := (hqs q hq).1.pos
      rw [div_le_div_iff₀ hreal (by positivity), one_mul]
      exact_mod_cast Nat.div_mul_le_self p (q^2)
    _ ≤ _ := AS.combined_bounds hqs

open scoped Classical in
theorem as_square_loss {p : ℕ} (hp : p.Prime) :
    (((Finset.Ico 1 p).filter (fun x => ∃ q : ℕ, q.Prime ∧ 53 ≤ q ∧ q^2 ∣ x)).card : ℝ)
      / p ≤ 0.00391 :=
  as_square_loss_subset hp (Finset.filter_subset _ _) (fun _ h => (mem_filter.mp h).2)

end Brennan
end

end

/-! ## Pairs with squarefree coordinates -/

section

noncomputable section
namespace Brennan
open Finset

def sfShared (p q : ℕ) : ℕ :=
  ((Finset.Ico 1 p).filter (fun x => q ∣ x ∧ q ∣ invP p x ∧
    Squarefree x ∧ Squarefree (invP p x))).card

end Brennan
end

end

/-! ## Prime ranges -/

section

noncomputable section
namespace Brennan
open Finset

def primeA (s : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊12*s⌋₊).filter (fun q => 1000 ≤ q ∧ (q:ℝ) ≤ s / 12)

def primeB (s : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊12*s⌋₊).filter (fun q => s / 12 < (q:ℝ))

def midCost (s : ℝ) (q : ℕ) : ℝ :=
  3.18 * (s^2 / (q:ℝ)) ^ (0.4:ℝ) * (s^2 / (q:ℝ)^2 + 1) / s^2

end Brennan
end

end

/-! ## Summing the common-prime bounds -/

section

namespace Brennan
open Finset

def apGood (p : ℕ) : Bool :=
  if Nat.ble p 90 then Nat.ble 2 p && p.minFac == p else p.gcd (Nat.factorial 90) == 1

def apScan : ℕ → ℕ → ℕ × ℕ
  | 0, t => if apGood (t+1) then
      (if Nat.ble 1000 (t+1) then 1 else 0, t+1) else (0,1)
  | k+1, t =>
      let l := apScan k t
      let r := apScan k (t + 2^k)
      (l.1 + r.1, l.2 * r.2)

theorem apScan_check₁ : 8192 ^ (apScan 12 0).1 * 2^320 ≤ (apScan 12 0).2 := by
  decide +kernel

theorem apScan_check₂ : 8192 ^ (apScan 12 4096).1 ≤ 2^320 * (apScan 12 4096).2 := by
  decide +kernel

end Brennan

namespace Brennan
open Finset

def apCount (n : ℕ) : ℕ := ((Nat.primesLE n).filter (fun q => 1000 ≤ q)).card

theorem apGood_iff (p : ℕ) (h : p ≤ 8192) : apGood p = true ↔ p.Prime := by
  simp only [apGood, Nat.ble_eq]
  split
  · simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.prime_def_minFac]
  · rename_i h₀
    simp only [beq_iff_eq,
      Nat.coprime_factorial_iff (by omega : p ≠ 1)]
    constructor
    · intro hm
      by_contra hc
      have hm' : 91 ≤ p.minFac := by omega
      have he := Nat.mul_le_mul hm' hm'
      have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hc
      rw [pow_two] at hs
      omega
    · intro hp
      rw [hp.minFac_eq]
      omega

theorem apStep (t : ℕ) :
    apCount (t+1) = apCount t + (if (t+1).Prime then if 1000 ≤ t+1 then 1 else 0 else 0) ∧
    primorial (t+1) = primorial t * (if (t+1).Prime then t+1 else 1) := by
  have ht := Nat.notMem_primesLE t
  have hd : t+1 ∉ (Nat.primesLE t).filter (fun q => 1000 ≤ q) := by simp [ht]
  simp only [apCount, primorial_eq_prod_primesLE, Nat.primesLE_succ]
  by_cases hp : (t+1).Prime
  · by_cases h : 1000 ≤ t+1
    · simp only [if_pos hp, filter_insert, if_pos h, card_insert_of_notMem hd,
        prod_insert ht, mul_comm, and_self]
    · simp [hp, h, filter_insert, prod_insert ht, mul_comm]
  · simp [hp]

theorem apScan_spec (k t : ℕ) (h : t + 2 ^ k ≤ 8192) :
    apCount (t + 2 ^ k) = apCount t + (apScan k t).1 ∧
    primorial (t + 2 ^ k) = primorial t * (apScan k t).2 := by
  induction k generalizing t with
  | zero =>
    rw [pow_zero] at *
    simp only [apScan, apGood_iff _ h, Nat.ble_eq]
    have s := apStep t
    by_cases hp : (t+1).Prime <;> simpa [hp] using s
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, ← Nat.add_assoc] at *
    have h₁ := ih t ((Nat.le_add_right _ _).trans h)
    have h₂ := ih (t+2^k) h
    rw [h₂.1,h₂.2,h₁.1,h₁.2,apScan,Nat.add_assoc,Nat.mul_assoc]
    exact ⟨rfl, rfl⟩

theorem apGlue {a b c d k : ℕ} (ha : a * k ≤ c) (hb : b ≤ k * d) : a * b ≤ c * d := by
  exact (Nat.mul_le_mul_left a hb).trans (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right d ha)

theorem ap8192 : 8192^apCount 8192 ≤ primorial 8192 := by
  obtain ⟨hc,hp⟩ := apScan_spec 12 0 (by decide)
  obtain ⟨hc',hp'⟩ := apScan_spec 12 4096 (by decide)
  change apCount 4096 = apCount 0 + (apScan 12 0).1 at hc
  change primorial 4096 = primorial 0 * (apScan 12 0).2 at hp
  change apCount 8192 = apCount 4096 + (apScan 12 4096).1 at hc'
  change primorial 8192 = primorial 4096 * (apScan 12 4096).2 at hp'
  have h0 : apCount 0 = 0 := by simp [apCount]
  rw [hc', hp', hc, hp, primorial_zero, h0, zero_add, one_mul, pow_add]
  exact apGlue apScan_check₁ apScan_check₂

theorem apProd (n : ℕ) (hn : 8192 ≤ n) :
    8192 ^ apCount n ≤ primorial n := by
  induction n, hn using Nat.le_induction with
  | base => exact ap8192
  | succ n hn ih =>
    rw [(apStep n).1, (apStep n).2, Nat.pow_add]
    apply Nat.mul_le_mul ih
    by_cases hp : (n+1).Prime
    · rw [if_pos hp, if_pos hp, if_pos (by omega : 1000 ≤ n+1), pow_one]
      omega
    · rw [if_neg hp, if_neg hp, pow_zero]

theorem apDensity_large {n : ℕ} (hn : 8192 ≤ n) : 13 * apCount n ≤ 2*n := by
  have h := (apProd n hn).trans (primorial_le_four_pow n)
  change (2^13)^(apCount n) ≤ (2^2)^n at h
  rw [← pow_mul, ← pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem apCount_mono : Monotone apCount := by
  intro a b hab
  exact card_le_card (filter_subset_filter _ (Nat.primesLE_mono hab))

theorem apCount_small : apCount 4096 = 396 ∧ apCount 5120 = 517 ∧
    apCount 6144 = 633 ∧ apCount 8192 = 860 := by
  have h : (apScan 12 0).1 = 396 ∧ (apScan 10 4096).1 = 121 ∧
      (apScan 10 5120).1 = 116 ∧ (apScan 11 6144).1 = 227 := by
    decide +kernel
  have h₀ : apCount 0 = 0 := by simp [apCount]
  have h₁ : apCount 4096 = apCount 0 + (apScan 12 0).1 := (apScan_spec 12 0 (by decide)).1
  have h₂ : apCount 5120 = apCount 4096 + (apScan 10 4096).1 :=
    (apScan_spec 10 4096 (by decide)).1
  have h₃ : apCount 6144 = apCount 5120 + (apScan 10 5120).1 :=
    (apScan_spec 10 5120 (by decide)).1
  have h₄ : apCount 8192 = apCount 6144 + (apScan 11 6144).1 :=
    (apScan_spec 11 6144 (by decide)).1
  rw [h₄,h₃,h₂,h₁,h₀,h.1,h.2.1,h.2.2.1,h.2.2.2]
  decide

theorem apDensity {n : ℕ} (hn : 2900 ≤ n) : 13 * apCount n ≤ 2*n := by
  by_cases hl : 8192 ≤ n
  · exact apDensity_large hl
  obtain ⟨h₁,h₂,h₃,h₄⟩ := apCount_small
  by_cases hc : n ≤ 4096
  · have := apCount_mono hc
    omega
  by_cases hd : n ≤ 5120
  · have := apCount_mono hd
    omega
  by_cases he : n ≤ 6144
  · have := apCount_mono he
    omega
  have := apCount_mono (Nat.le_of_not_ge hl)
  omega

end Brennan

namespace Brennan
noncomputable section

def apH (z : ℝ) : ℝ := z ^ (-2.4 : ℝ) + z ^ (-0.4 : ℝ)
def apG (z : ℝ) : ℝ := z ^ (0.6 : ℝ) / 0.6 - z ^ (-1.4 : ℝ) / 1.4
def apF (t : ℝ) : ℝ := 2.5 * min t (1/12) + 0.006 * apG (max t (1/12))

theorem apH_anti {x y : ℝ} (hx : 0 < x) (he : x ≤ y) : apH y ≤ apH x :=
  add_le_add (Real.rpow_le_rpow_of_nonpos hx he (by norm_num))
    (Real.rpow_le_rpow_of_nonpos hx he (by norm_num))

theorem apG_step {x y : ℝ} (hx : 0 < x) (he : x ≤ y) :
    (y-x) * apH y ≤ apG y - apG x := by
  have hy : 0 < y := hx.trans_le he
  have hcomp : 1 - x/y ≤ y/x - 1 := by
    field_simp
    linarith only [sq_nonneg (y-x)]
  have h1 : 1 + 1.4 * (1 - x/y) ≤ (x/y) ^ (-1.4 : ℝ) := by
    rw [Real.rpow_neg_eq_inv_rpow, inv_div]
    have hb := one_add_mul_self_le_rpow_one_add
      (show -1 ≤ y/x - 1 by linarith only [div_nonneg hy.le hx.le])
      (show (1:ℝ) ≤ 1.4 by norm_num)
    rw [show 1 + (y/x-1) = y/x by ring] at hb
    linarith only [hb,hcomp]
  have h2 : (x/y) ^ (0.6 : ℝ) ≤ 1 + 0.6 * (x/y-1) := by
    have hb := rpow_one_add_le_one_add_mul_self
      (show -1 ≤ x/y - 1 by linarith only [div_nonneg hx.le hy.le])
      (show (0:ℝ) ≤ 0.6 by norm_num) (by norm_num)
    rwa [show 1 + (x/y-1) = x/y by ring] at hb
  rw [Real.div_rpow hx.le hy.le, le_div_iff₀ (Real.rpow_pos_of_pos hy _)] at h1
  rw [Real.div_rpow hx.le hy.le, div_le_iff₀ (Real.rpow_pos_of_pos hy _)] at h2
  unfold apG apH
  rw [show (-2.4:ℝ) = -1.4 - 1 by norm_num, show (-0.4:ℝ) = 0.6 - 1 by norm_num,
    Real.rpow_sub_one hy.ne', Real.rpow_sub_one hy.ne']
  field_simp at h1 h2 ⊢
  linarith only [h1,h2]

theorem apH_top : 0.006 * apH (1/12) ≤ 2.5 := by
  have h : (12:ℝ) ^ (0.4:ℝ) ≤ 2.71 := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 12)]
    norm_num
  unfold apH
  rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_neg_eq_inv_rpow,
    show ((1:ℝ)/12)⁻¹ = 12 by norm_num,
    show (2.4:ℝ) = (0.4:ℝ) + 2 by norm_num,
    Real.rpow_add (by norm_num : (0:ℝ) < 12)]
  norm_num
  linarith only [h]

theorem apF_small {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1/12) :
    2.5 * (y-x) = apF y - apF x := by
  unfold apF
  rw [min_eq_left hy, max_eq_right hy, min_eq_left (hxy.trans hy), max_eq_right (hxy.trans hy)]
  ring

theorem apF_mid {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (hz : 1/12 ≤ z) :
    0.006 * apH z * (y-x) ≤ apF y - apF x := by
  have ht : 0.006 * apH z ≤ 2.5 := by
    apply le_trans _ apH_top
    exact mul_le_mul_of_nonneg_left (apH_anti (by norm_num) hz) (by norm_num)
  have m1 := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (min_le_min_right (1/12) hxy))
  have hx : 0 < max x (1/12) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/12) (le_max_right _ _)
  have hy : 0 < max y (1/12) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/12) (le_max_right _ _)
  have hmax : max x (1/12) ≤ max y (1/12) := max_le_max_right _ hxy
  have h' := mul_le_mul_of_nonneg_left (apH_anti hy (max_le hyz hz)) (sub_nonneg.mpr hmax)
  have m2 := h'.trans (apG_step hx hmax)
  have me : y - x = min y (1/12) - min x (1/12) + (max y (1/12) - max x (1/12)) := by
    linarith only [min_add_max y (1/12),min_add_max x (1/12)]
  rw [me]
  unfold apF
  linarith only [m1,m2]

theorem apF_final {x : ℝ} (hx : x ≤ 12) :
    apF x - apF 0 ≤ 0.0608 * (13/2) := by
  have h12 : (12:ℝ) ^ (0.6 : ℝ) ≤ 4.45 := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 12)]
    norm_num
  have h12inv : (1/12:ℝ) ^ (-1.4 : ℝ) ≤ 12 * 2.71 := by
    rw [Real.rpow_neg_eq_inv_rpow, show ((1:ℝ)/12)⁻¹ = 12 by norm_num]
    apply le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 12)]
    norm_num
  have hm : 0 < max x (1/12) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/12) (le_max_right _ _)
  have he := (Real.rpow_le_rpow hm.le (max_le hx (by norm_num)) (by norm_num : (0:ℝ) ≤ 0.6)).trans h12
  have hp := Real.rpow_pos_of_pos hm (-1.4)
  have hn := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/12) 0.6
  unfold apF apG
  rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1/12), max_eq_right (by norm_num : (0:ℝ) ≤ 1/12)]
  have hmin := min_le_right x (1/12)
  norm_num at he hp h12inv hn ⊢
  linarith only [hmin,he,hp,h12inv,hn]

end
end Brennan

namespace Brennan
noncomputable section

theorem apScale_le {s : ℝ} (hs : 34816 ≤ s) :
    3.18 * s ^ (-0.6 : ℝ) ≤ 0.006 := by
  have he := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 34816) hs
    (by norm_num : (-0.6:ℝ) ≤ 0)
  apply le_trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3.18))
  apply le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num)
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 34816),
    show (-0.6:ℝ) * (5:ℕ) = -(3:ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 34816)]
  norm_num

theorem apNormalize {s : ℝ} {q : ℕ} (hs : 0 < s) (hq : 0 < (q:ℝ)) :
    midCost s q * s = 3.18 * s ^ (-0.6 : ℝ) * apH ((q:ℝ)/s) := by
  let z := (q:ℝ) / s
  have hz : 0 < z := div_pos hq hs
  have h₁ : s ^ 2 / (q:ℝ) = s / z := by
    unfold z
    field_simp
  have h₂ : s ^ 2 / (q:ℝ)^2 = 1 / z ^ 2 := by
    unfold z
    field_simp
  have he : 3.18 * s ^ (-0.6 : ℝ) = 3.18 * (s ^ (0.4:ℝ) / s) := by
    rw [show (-0.6:ℝ) = 0.4-1 by norm_num, Real.rpow_sub_one hs.ne']
  have ht : apH z = (1 / z^2 + 1) / z ^ (0.4:ℝ) := by
    unfold apH
    rw [Real.rpow_neg hz.le, Real.rpow_neg hz.le,
      show (2.4:ℝ) = 0.4 + 2 by norm_num, Real.rpow_add hz, Real.rpow_two]
    ring
  unfold midCost
  rw [h₁, h₂, he, ht, Real.div_rpow hs.le hz.le]
  field_simp

theorem apMid_le {s : ℝ} {q : ℕ} (hs : 34816 ≤ s) (hq : s/12 < (q:ℝ)) :
    midCost s q * s ≤ 0.006 * apH ((q:ℝ)/s) := by
  have hs' : 0 < s := by linarith
  have hq' : 0 < (q:ℝ) := by linarith
  rw [apNormalize hs' hq']
  apply mul_le_mul_of_nonneg_right (apScale_le hs)
  unfold apH
  positivity

end
end Brennan

namespace Brennan
noncomputable section
open Finset

def apRank (s : ℝ) (n : ℕ) : ℝ := (13/2) * n / s

def apWeight (s : ℝ) (q : ℕ) : ℝ :=
  if (q:ℝ) ≤ s/12 then 2.5/s else midCost s q

theorem apRank_le {s x : ℝ} {T : Finset ℕ} (hs : 0 < s) (hx : 2900 ≤ x)
    (ht : ∀ q ∈ T, 1000 ≤ q ∧ q.Prime) (hb : ∀ q ∈ T, (q:ℝ) ≤ x) :
    apRank s T.card ≤ x/s := by
  have hh : 2900 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; exact hx)
  have hcnt : T.card ≤ apCount ⌊x⌋₊ := by
    apply Finset.card_le_card
    intro q hq
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor (hb q hq), (ht q hq).2⟩,
      (ht q hq).1⟩
  have h := (Nat.mul_le_mul_left 13 hcnt).trans (apDensity hh)
  unfold apRank
  apply div_le_div_of_nonneg_right _ hs.le
  have he : 13 * (T.card:ℝ) ≤ 2 * (⌊x⌋₊:ℝ) := by exact_mod_cast h
  linarith only [he,Nat.floor_le (show 0 ≤ x by linarith)]

theorem apWeight_step {s : ℝ} (hs : 34816 ≤ s)
    (q : ℕ) (T : Finset ℕ) (hm : ∀ n ∈ T, n < q)
    (ht : ∀ n ∈ insert q T, 1000 ≤ n ∧ n.Prime) :
    (13/2) * apWeight s q ≤ apF (apRank s (insert q T).card) - apF (apRank s T.card) := by
  have hs' : 0 < s := by linarith only [hs]
  have hne : q ∉ T := fun h => (lt_irrefl q) (hm _ h)
  have hb : ∀ n ∈ insert q T, (n:ℝ) ≤ q := by
    intro n hn
    rcases mem_insert.mp hn with rfl|hn
    · exact le_rfl
    · exact_mod_cast (hm n hn).le
  have hd : apRank s (insert q T).card - apRank s T.card = (13/2)/s := by
    rw [card_insert_of_notMem hne]
    unfold apRank
    push_cast
    ring
  have hr : apRank s T.card ≤ apRank s (insert q T).card := by
    rw [← sub_nonneg, hd]
    positivity
  unfold apWeight
  split
  · rename_i hq
    have hr' : apRank s (insert q T).card ≤ 1/12 := by
      have h := apRank_le hs' (show 2900 ≤ s/12 by linarith only [hs]) ht
        (fun n hn => (hb n hn).trans hq)
      exact h.trans (by field_simp; linarith)
    rw [← apF_small hr hr', hd]
    exact le_of_eq (by ring)
  · rename_i hq
    have hr' := apRank_le hs' (show 2900 ≤ (q:ℝ) by linarith only [hs,hq]) ht hb
    have hz : 1/12 ≤ (q:ℝ)/s := by
      rw [le_div_iff₀ hs']
      linarith only [hq]
    apply le_trans _ (apF_mid hr hr' hz)
    rw [hd]
    have h := mul_le_mul_of_nonneg_right (apMid_le hs (lt_of_not_ge hq)) (by
      positivity : (0:ℝ) ≤ (13/2)/s)
    have he : midCost s q * s * ((13/2)/s) = 13/2 * midCost s q := by field_simp
    rwa [he] at h

theorem apTelescope {s : ℝ} (hs : 34816 ≤ s) (T : Finset ℕ)
    (ht : ∀ n ∈ T, 1000 ≤ n ∧ n.Prime) :
    13/2 * ∑ q ∈ T, apWeight s q ≤ apF (apRank s T.card) - apF 0 := by
  induction T using Finset.induction_on_max with
  | empty => simp [apRank]
  | insert q T hm ih =>
    have h := ih (fun n hn => ht n (mem_insert_of_mem hn))
    rw [sum_insert (show q ∉ T from fun h => (lt_irrefl q) (hm _ h)), mul_add]
    linarith only [h,apWeight_step hs q T hm ht]

theorem prime_cost_bound {s : ℝ} (hs : 34816 ≤ s) :
    2.5 * ((primeA s).card:ℝ) / s + (∑ q ∈ primeB s, midCost s q) ≤ 0.0608 := by
  have hs' : 0 < s := by linarith only [hs]
  have hd : Disjoint (primeA s) (primeB s) := by
    rw [disjoint_left]
    intro q ha hb
    exact (not_lt_of_ge (mem_filter.mp ha).2.2) (mem_filter.mp hb).2
  have ht : ∀ q ∈ primeA s ∪ primeB s, 1000 ≤ q ∧ q.Prime ∧ (q:ℝ) ≤ 12*s := by
    intro q hq
    rcases mem_union.mp hq with h|h
    · obtain ⟨hp,hn,_⟩ := mem_filter.mp h
      exact ⟨hn,Nat.prime_of_mem_primesLE hp,
        (Nat.le_floor_iff (by positivity)).mp (Nat.le_of_mem_primesLE hp)⟩
    · obtain ⟨hp,hb⟩ := mem_filter.mp h
      have hl : 1000 ≤ q := by
        have : 1000 ≤ (q:ℝ) := by linarith only [hb,hs]
        exact_mod_cast this
      exact ⟨hl,Nat.prime_of_mem_primesLE hp,
        (Nat.le_floor_iff (by positivity)).mp (Nat.le_of_mem_primesLE hp)⟩
  have hp : ∀ q ∈ primeA s ∪ primeB s, 1000 ≤ q ∧ q.Prime := fun q hq =>
    ⟨(ht q hq).1,(ht q hq).2.1⟩
  have hr : apRank s (primeA s ∪ primeB s).card ≤ 12 := by
    apply (apRank_le hs' (show 2900 ≤ 12*s by linarith only [hs]) hp
      (fun q hq => (ht q hq).2.2)).trans
    rw [mul_div_cancel_right₀ _ hs'.ne']
  have h := (apTelescope hs _ hp).trans (apF_final hr)
  have ha : ∑ q ∈ primeA s, apWeight s q = 2.5 * ((primeA s).card:ℝ) / s := by
    calc
      _ = ∑ _q ∈ primeA s, 2.5/s := sum_congr rfl fun q hq => if_pos (mem_filter.mp hq).2.2
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hb : ∑ q ∈ primeB s, apWeight s q = ∑ q ∈ primeB s, midCost s q :=
    sum_congr rfl fun q hq => if_neg (not_le_of_gt (mem_filter.mp hq).2)
  rw [sum_union hd,ha,hb] at h
  linarith only [h]

end
end Brennan

end

/-! ## The cofactor product -/

section

noncomputable section
namespace Brennan
open Finset

def apmShared (p q : ℕ) : Finset ℕ :=
  (Ico 1 p).filter (fun x => q ∣ x ∧ q ∣ invP p x ∧
    Squarefree x ∧ Squarefree (invP p x))

def apmValue (p q x : ℕ) : ℕ := (x / q) * (invP p x / q)

def apmValues (p q : ℕ) : Finset ℕ := (apmShared p q).image (apmValue p q)

theorem apmValue_bound {p q m : ℕ} (hp : p.Prime) (hm : m ∈ apmValues p q) :
    0 < m ∧ m * q^2 ≤ p^2 ∧ (m:ZMod p) * (q:ZMod p)^2 = 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨x, hx, hmx⟩ := mem_image.mp hm
  obtain ⟨hx', hd, hd', _⟩ := mem_filter.mp hx
  obtain ⟨hx1,hxp⟩ := mem_Ico.mp hx'
  have hmul : m * q^2 = x * invP p x := by
    calc
      _ = (q * (x / q)) * (q * (invP p x / q)) := by rw [← hmx, apmValue]; ring
      _ = _ := by rw [Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hd']
  have hinv : (m:ZMod p) * (q:ZMod p)^2 = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, hmul, Nat.cast_mul, invP, ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one x
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx1 hxp)).symm
  refine ⟨Nat.pos_of_ne_zero ?_, ?_, hinv⟩
  · intro he
    let : Fact (1 < p) := ⟨hp.one_lt⟩
    simp [he] at hinv
  · rw [hmul, sq]
    exact Nat.mul_le_mul hxp.le (ZMod.val_lt _).le

/-- All possible products of the two cofactors lie in one residue class.
Their integer quotients by p therefore separate them. -/
theorem apmValues_card {p q : ℕ} (hp : p.Prime) (hq : 0 < q) :
    (apmValues p q).card ≤ p / q^2 + 1 := by
  have h : (apmValues p q).card ≤ (range (p / q^2 + 1)).card := by
    refine card_le_card_of_injOn (fun m => m / p) ?_ ?_
    · intro m hm
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le (pow_pos hq 2)).mpr
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      calc
        _ = (m / p) * p * q^2 := by ring
        _ ≤ m * q^2 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ ≤ _ := by rw [← sq]; exact (apmValue_bound hp hm).2.1
    · intro m hm n hn he
      change m / p = n / p at he
      have hz : (m:ZMod p) = (n:ZMod p) := by
        calc
          _ = m * ((n:ZMod p) * (q:ZMod p)^2) := by rw [(apmValue_bound hp hn).2.2, mul_one]
          _ = n * ((m:ZMod p) * (q:ZMod p)^2) := by ring
          _ = _ := by rw [(apmValue_bound hp hm).2.2, mul_one]
      have hr := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast] at hr
      calc
        _ = m % p + p * (m / p) := (Nat.mod_add_div m p).symm
        _ = n % p + p * (n / p) := by rw [hr, he]
        _ = n := Nat.mod_add_div n p
  simpa only [card_range] using h

end Brennan
end

end

/-! ## Divisors in short multiplicative intervals -/

section

namespace Brennan.AW
open Finset

def seed : Finset ℕ := Nat.primesLE 13

def value (S : Finset ℕ) : ℕ := ∏ r ∈ S, r

/-- Products of subsets of the six smallest primes, in increasing order. -/
def products : List ℕ :=
  [1, 2, 3, 5, 6, 7, 10, 11, 13, 14,
   15, 21, 22, 26, 30, 33, 35, 39, 42, 55,
   65, 66, 70, 77, 78, 91, 105, 110, 130, 143,
   154, 165, 182, 195, 210, 231, 273, 286, 330, 385,
   390, 429, 455, 462, 546, 715, 770, 858, 910, 1001,
   1155, 1365, 1430, 2002, 2145, 2310, 2730, 3003, 4290, 5005,
   6006, 10010, 15015, 30030]

theorem products_cover : seed.powerset.image value ⊆ products.toFinset := by
  decide +kernel

theorem mem_products {S : Finset ℕ} (h : S ⊆ seed) : value S ∈ products :=
  List.mem_toFinset.mp (products_cover (mem_image_of_mem value (mem_powerset.mpr h)))

/-- For a fixed starting entry x, check each possible last entry y. -/
def row (g x : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | k, y::ys => Nat.ble ((k+1)^5*x) (64*g*y) && row g x (k+1) ys

def windows (g : ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => row g x 0 (x::xs) && windows g xs

def entries (g : ℕ) : List ℕ := products.filter (fun u => Nat.beq (g.mod u) 0)

theorem checked : products.all (fun g => windows g (entries g)) = true := by
  decide +kernel

theorem row_spec (g x k : ℕ) (ys : List ℕ) (h : row g x k ys = true)
    (J : Finset ℕ) (hne : J.Nonempty) (hsub : ∀ z ∈ J, z ∈ ys) :
    ∃ y ∈ J, (k+J.card)^5*x ≤ 64*g*y := by
  induction ys generalizing k J with
  | nil =>
    obtain ⟨z,hz⟩ := hne
    exact False.elim (List.not_mem_nil (hsub z hz))
  | cons y ys ih =>
    simp only [row, Bool.and_eq_true, Nat.ble_eq] at h
    by_cases hE : (J.erase y).Nonempty
    · have hs : ∀ z ∈ J.erase y, z ∈ ys := by
        intro z hz
        obtain ⟨hzy,hz'⟩ := mem_erase.mp hz
        exact (List.mem_cons.mp (hsub _ hz')).resolve_left hzy
      obtain ⟨z,hz,hbound⟩ := ih (k+1) h.2 _ hE hs
      refine ⟨z,(mem_erase.mp hz).2,le_trans ?_ hbound⟩
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_left
      by_cases hy : y ∈ J
      · rw [card_erase_of_mem hy]
        omega
      · rw [erase_eq_of_notMem hy]
        omega
    · have hu : ∀ z ∈ J, z = y := by
        intro z hz
        exact by_contra fun hzy => hE ⟨z,mem_erase.mpr ⟨hzy,hz⟩⟩
      obtain ⟨z,hz⟩ := hne
      have hc : J.card ≤ 1 :=
        card_le_one.mpr fun a ha b hb => (hu a ha).trans (hu b hb).symm
      refine ⟨y,hu z hz ▸ hz,le_trans ?_ h.1⟩
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_left hc k) 5)

theorem windows_spec (g : ℕ) (xs : List ℕ) (h : windows g xs = true)
    (J : Finset ℕ) (hne : J.Nonempty) (hsub : ∀ z ∈ J, z ∈ xs) :
    ∃ x ∈ J, ∃ y ∈ J, J.card^5*x ≤ 64*g*y := by
  induction xs with
  | nil =>
    obtain ⟨z,hz⟩ := hne
    exact False.elim (List.not_mem_nil (hsub z hz))
  | cons x xs ih =>
    rw [windows, Bool.and_eq_true] at h
    by_cases hx : x ∈ J
    · refine ⟨x,hx,?_⟩
      simpa only [zero_add] using row_spec g x 0 (x::xs) h.1 J hne hsub
    · refine ih h.2 ?_
      intro z hz
      exact (List.mem_cons.mp (hsub _ hz)).resolve_left (fun hzx => hx (hzx ▸ hz))

/-- The certified list need only contain the possible entries. Its first and
last selected entries give the estimate even for subsets with gaps. -/
theorem window {S : Finset ℕ} (hS : S ⊆ seed) (J : Finset ℕ) (hne : J.Nonempty)
    (hsub : ∀ z ∈ J, z ∈ products ∧ z ∣ value S) :
    ∃ x ∈ J, ∃ y ∈ J, J.card^5*x ≤ 64*value S*y := by
  have h := List.all_eq_true.mp checked (value S) (mem_products hS)
  apply windows_spec _ _ h J hne
  intro z hz
  obtain ⟨hz',hd⟩ := hsub z hz
  exact List.mem_filter.mpr ⟨hz',Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd)⟩

end Brennan.AW

noncomputable section
namespace Brennan.AW
open Finset

def small (m : ℕ) : Finset ℕ := m.primeFactors ∩ seed

def large (m : ℕ) : Finset ℕ := m.primeFactors \ seed

def fiber (p q m : ℕ) : Finset ℕ :=
  (apmShared p q).filter (fun x => apmValue p q x = m)

def part (p q m : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (fiber p q m).filter (fun x => large (x/q) = T)

def u (q x : ℕ) : ℕ := value (small (x/q))

lemma value_pos {m : ℕ} {T : Finset ℕ} (h : T ⊆ m.primeFactors) : 0 < value T :=
  prod_pos fun _ hr => (Nat.prime_of_mem_primeFactors (h hr)).pos

lemma split_value (m : ℕ) : value (small m) * value (large m) = value m.primeFactors :=
  prod_inter_mul_prod_sdiff _ _ _

lemma fiber_subset {p q m x : ℕ} (hm : 0 < m) (hx : x ∈ fiber p q m) :
    (x/q).primeFactors ⊆ m.primeFactors := by
  apply Nat.primeFactors_mono _ hm.ne'
  rw [← (mem_filter.mp hx).2, apmValue]
  exact dvd_mul_right _ _

lemma u_ok {p q m x : ℕ} (hm : 0 < m) (hx : x ∈ fiber p q m) :
    u q x ∈ products ∧ u q x ∣ value (small m) := by
  refine ⟨mem_products inter_subset_right, ?_⟩
  exact prod_dvd_prod_of_subset _ _ _ (inter_subset_inter_right (fiber_subset hm hx))

lemma factor {p q m x : ℕ} {T : Finset ℕ} (hx : x ∈ part p q m T) :
    u q x * value T = x/q := by
  obtain ⟨hx', hT⟩ := mem_filter.mp hx
  obtain ⟨_, hd, _, hs, _⟩ := mem_filter.mp (mem_filter.mp hx').1
  rw [← hT, u, split_value]
  exact Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))

lemma recover {p q m x : ℕ} {T : Finset ℕ} (hx : x ∈ part p q m T) :
    q * (u q x * value T) = x := by
  rw [factor hx]
  exact Nat.mul_div_cancel' (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).2.1

lemma u_inj (p q m : ℕ) (T : Finset ℕ) : Set.InjOn (u q) (part p q m T : Set ℕ) := by
  intro x hx y hy he
  calc
    x = q * (u q x * value T) := (recover hx).symm
    _ = q * (u q y * value T) := by rw [he]
    _ = y := recover hy

/-- Two first cofactors with the same large prime factors differ by the ratio
of their small parts. Pair the larger one with the other inverse. -/
lemma cross {p q m x y : ℕ} {T : Finset ℕ} (hp : p.Prime)
    (hx : x ∈ part p q m T) (hy : y ∈ part p q m T) :
    m * u q y * q^2 ≤ u q x * p^2 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hx', hxm⟩ := mem_filter.mp (mem_filter.mp hx).1
  have hy' := (mem_filter.mp (mem_filter.mp hy).1).1
  have hyp := (mem_Ico.mp (mem_filter.mp hy').1).2
  have hxp : invP p x < p := ZMod.val_lt _
  have hd := (mem_filter.mp hx').2.2.1
  calc
    m * u q y * q^2 = ((u q x * value T) * (invP p x / q)) * u q y * q^2 := by
      rw [factor hx]
      exact congrArg (fun n => n * u q y * q^2) hxm.symm
    _ = u q x * ((q * (u q y * value T)) * (q * (invP p x / q))) := by ring
    _ = u q x * (y * invP p x) := by rw [recover hy, Nat.mul_div_cancel' hd]
    _ ≤ u q x * p^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hyp.le hxp.le)

/-- A window bounds the number of choices for fixed large factors.
Multiplication by the radical of m costs at most m itself. -/
lemma part_bound {p q m : ℕ} (hp : p.Prime) (hm : 0 < m) (T : Finset ℕ) :
    (part p q m T).card^5 * value (large m) * q^2 ≤ 64 * p^2 := by
  by_cases hne : (part p q m T).Nonempty
  · let J := (part p q m T).image (u q)
    have hsub : ∀ z ∈ J, z ∈ products ∧ z ∣ value (small m) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact u_ok hm (mem_filter.mp hx).1
    obtain ⟨a, ha, b, hb, hc⟩ := window (S := small m) inter_subset_right J
      (image_nonempty.mpr hne) hsub
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have hJ : J.card = (part p q m T).card := card_image_of_injOn (u_inj p q m T)
    have hrad : value (small m) * value (large m) ≤ m := by
      rw [split_value]
      exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    have hu : 0 < u q x := value_pos inter_subset_left
    have hg : 0 < value (small m) := value_pos inter_subset_left
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hu hg)
    rw [← hJ]
    calc
      _ = (J.card^5 * u q x) * (value (small m) * value (large m)) * q^2 := by ring
      _ ≤ (64 * value (small m) * u q y) * m * q^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hrad)
      _ = 64 * value (small m) * (m * u q y * q^2) := by ring
      _ ≤ 64 * value (small m) * (u q x * p^2) :=
        Nat.mul_le_mul_left _ (cross hp hx hy)
      _ = _ := by ring
  · simp [not_nonempty_iff_eq_empty.mp hne]

lemma fiber_bound {p q m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    ∃ D : ℕ, (fiber p q m).card ≤ 2^(large m).card * D ∧
      D^5 * value (large m) * q^2 ≤ 64 * p^2 := by
  let ts := (large m).powerset
  have hmap : Set.MapsTo (fun x => large (x/q)) (fiber p q m : Set ℕ) ts := by
    intro x hx
    exact mem_powerset.mpr (sdiff_subset_sdiff (fiber_subset hm hx) (by rfl))
  have hne : ts.Nonempty := ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨T,_,hT⟩ := exists_max_image ts (fun T => (part p q m T).card) hne
  refine ⟨_,?_,part_bound hp hm T⟩
  rw [card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _ ∈ ts, (part p q m T).card := sum_le_sum hT
    _ = _ := by rw [sum_const, smul_eq_mul, card_powerset]

end Brennan.AW
end

noncomputable section
namespace Brennan
open Finset

namespace AW

/-- Apart from 17, 19, 23, 29 and 31, each large prime r has 32/r ≤ 1. -/
theorem ratios (m : ℕ) :
    (∏ r ∈ large m, (32:ℝ) / r) ≤ 3.18 ^ 5 / 64 := by
  let rest := Nat.primesLE 31 \ seed
  calc
    _ ≤ ∏ r ∈ large m ∩ rest, (32:ℝ) / r := by
      refine prod_le_prod_of_subset_of_le_one inter_subset_left (fun _ _ => by positivity) ?_
      intro r hr hns
      obtain ⟨hr', hn⟩ := mem_sdiff.mp hr
      have hpr := Nat.prime_of_mem_primeFactors hr'
      have hl : 32 ≤ r := Nat.lt_of_not_ge fun h =>
        hns (mem_inter.mpr ⟨hr, mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨h,hpr⟩,hn⟩⟩)
      apply div_le_one_of_le₀ _ (by positivity)
      exact_mod_cast hl
    _ ≤ ∏ r ∈ rest, (32:ℝ) / r := by
      refine prod_le_prod_of_subset_of_one_le inter_subset_right (fun _ _ => by positivity) ?_
      intro r hr _
      have hr' := (mem_sdiff.mp hr).1
      have h : 0 < (r:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hr').pos
      apply (one_le_div h).mpr
      exact_mod_cast (Nat.le_of_mem_primesLE hr').trans (by norm_num : 31 ≤ 32)
    _ ≤ _ := by
      rw [prod_div_distrib, prod_const, ← Nat.cast_prod,
        show rest.card = 5 by decide +kernel,
        show ∏ r ∈ rest, r = 6678671 by decide +kernel]
      norm_num

theorem fiber_real {m p q : ℕ} (hp : p.Prime) (hm : 0 < m) (hq : 0 < q) :
    ((fiber p q m).card:ℝ) ≤ 3.18 * ((p:ℝ)/q) ^ (0.4:ℝ) := by
  obtain ⟨D,hD,hb⟩ := fiber_bound (q := q) hp hm
  have hv : 0 < (value (large m):ℝ) := Nat.cast_pos.mpr (value_pos sdiff_subset)
  have h₁ := ratios m
  rw [prod_div_distrib, prod_const, ← Nat.cast_prod] at h₁
  change (32:ℝ)^(large m).card / value (large m) ≤ 3.18^5 / 64 at h₁
  rw [div_le_div_iff₀ hv (by norm_num)] at h₁
  have h₂ : (D:ℝ)^5 * value (large m) * (q:ℝ)^2 ≤ 64 * (p:ℝ)^2 := by
    exact_mod_cast hb
  refine le_trans (show ((fiber p q m).card:ℝ) ≤ (2:ℝ)^(large m).card * D by
    exact_mod_cast hD) ?_
  apply le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity)
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, show (2:ℝ)^5 = 32 by norm_num, mul_pow,
    ← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ (p:ℝ)/q),
    show (0.4:ℝ) * (5:ℕ) = 2 by norm_num, Real.rpow_two, div_pow,
    ← mul_div_assoc, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 64) hv)
  calc
    _ = ((32:ℝ)^(large m).card * 64) *
        ((D:ℝ)^5 * value (large m) * (q:ℝ)^2) := by ring
    _ ≤ (3.18^5 * value (large m)) * (64 * (p:ℝ)^2) :=
      mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = _ := by ring

end AW

theorem awShared_le {p q : ℕ} (hp : p.Prime) (hq : 0 < q) :
    (sfShared p q:ℝ) ≤ 3.18 * ((p:ℝ) / q) ^ (0.4:ℝ) * ((p:ℝ) / (q:ℝ)^2 + 1) := by
  have hval : ((apmValues p q).card:ℝ) ≤ (p:ℝ) / (q:ℝ)^2 + 1 := by
    calc
      _ ≤ ((p / q^2 + 1:ℕ):ℝ) := by exact_mod_cast apmValues_card hp hq
      _ ≤ _ := by
        rw [Nat.cast_add, Nat.cast_one, ← Nat.cast_pow]
        exact add_le_add_left Nat.cast_div_le _
  change ((apmShared p q).card:ℝ) ≤ _
  rw [card_eq_sum_card_image (apmValue p q), Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ apmValues p q, 3.18 * ((p:ℝ) / q) ^ (0.4:ℝ) := by
      exact sum_le_sum fun _ hm => AW.fiber_real hp (apmValue_bound hp hm).1 hq
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hval (by positivity)

end Brennan
end

end

/-! ## The intermediate common primes -/

section

namespace Brennan

theorem awShared_le_midCost {p q : ℕ} (hp : p.Prime)
    (hq : q ∈ primeB (Real.sqrt p)) : (sfShared p q:ℝ) / p ≤ midCost (Real.sqrt p) q := by
  rw [midCost, Real.sq_sqrt (by positivity)]
  refine div_le_div_of_nonneg_right (awShared_le hp ?_) (by positivity)
  exact (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1).pos

end Brennan

end

/-! ## The analytic range -/

section

noncomputable section
open Finset
open scoped Real Classical

namespace Brennan
namespace AF

def survivors (p : ℕ) :=
  (Ico 1 p).filter (fun x => ∀ q ∈ Nat.primesLE 47, ¬ q^2 ∣ x * invP p x)

def squareBad (p : ℕ) :=
  (Ico 1 p).filter (fun x => ∃ q : ℕ, q.Prime ∧ 53 ≤ q ∧ q^2 ∣ x)

def sharedSet (p q : ℕ) :=
  (Ico 1 p).filter (fun x => q ∣ x ∧ q ∣ invP p x)

def midSet (p q : ℕ) :=
  (Ico 1 p).filter (fun x => q ∣ x ∧ q ∣ invP p x ∧ Squarefree x ∧ Squarefree (invP p x))

def largeSet (p : ℕ) :=
  (Ico 1 p).filter (fun x =>
    ∃ q : ℕ, q.Prime ∧ 12 * Real.sqrt p < (q:ℝ) ∧ q ∣ x ∧ q ∣ invP p x)

def smallP := (Nat.primesLE 997).filter (fun q => 53 ≤ q)

lemma survive_dvd {p x q : ℕ} (hx : x ∈ survivors p) (hq : q.Prime)
    (hd : q^2 ∣ x * invP p x) : 53 ≤ q := by
  have h : 47 < q := lt_of_not_ge fun h =>
    (mem_filter.mp hx).2 q (Nat.mem_primesLE.mpr ⟨h,hq⟩) hd
  by_contra! hn
  have : q = 48 ∨ q = 49 ∨ q = 50 ∨ q = 51 ∨ q = 52 := by omega
  rcases this with h|h|h|h|h <;> subst q <;> exact absurd hq (by decide)

lemma sq_of_survive {p x a : ℕ} (hx : x ∈ survivors p) (ha : a ∈ Ico 1 p)
    (hd : a ∣ x * invP p x) (hs : a ∉ squareBad p) : Squarefree a := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hq₂
  rw [← sq] at hq₂
  exact hs (mem_filter.mpr ⟨ha, q, hq, survive_dvd hx hq (hq₂.trans hd), hq₂⟩)

variable {p : ℕ} [Fact p.Prime]

lemma invP_mem {x : ℕ} (hx : x ∈ Ico 1 p) : invP p x ∈ Ico 1 p := by
  refine mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr ?_, ZMod.val_lt _⟩
  intro h
  have hc : (x:ZMod p) ≠ 0 := cast_pos (mem_Ico.mp hx).1 (mem_Ico.mp hx).2
  apply inv_ne_zero hc
  apply ZMod.val_injective p
  rw [ZMod.val_zero]
  exact h

lemma invP_twice {x : ℕ} (hx : x < p) : invP p (invP p x) = x := by
  rw [invP, invP, ZMod.natCast_zmod_val, inv_inv, ZMod.val_natCast_of_lt hx]

lemma cover (H : ¬ ∃ x : ℕ, 1 < x ∧ x < p ∧ Squarefree (x * invP p x)) :
    survivors p ⊆ {1} ∪ (squareBad p ∪ ((squareBad p).image (invP p) ∪
      (smallP.biUnion (sharedSet p) ∪ ((primeA √(p:ℝ)).biUnion (sharedSet p) ∪
        ((primeB √(p:ℝ)).biUnion (midSet p) ∪ largeSet p))))) := by
  intro x hx
  have hx' := (mem_filter.mp hx).1
  have hx₁ := (mem_Ico.mp hx').1
  have hx₂ := (mem_Ico.mp hx').2
  simp only [mem_union, mem_singleton]
  refine or_iff_not_imp_left.mpr (fun hx0 => ?_)
  refine or_iff_not_imp_left.mpr (fun hs₁ => ?_)
  refine or_iff_not_imp_left.mpr (fun hs₂ => ?_)
  have h₁ := sq_of_survive hx hx' (dvd_mul_right _ _) hs₁
  have h₂ : Squarefree (invP p x) := by
    refine sq_of_survive hx (invP_mem hx') (dvd_mul_left _ _) (fun hs => hs₂ ?_)
    exact mem_image.mpr ⟨_,hs,invP_twice hx₂⟩
  have hNs : ¬ Squarefree (x * invP p x) := fun h => H ⟨x,by omega,hx₂,h⟩
  rw [Nat.squarefree_iff_prime_squarefree] at hNs
  obtain ⟨q,hbad⟩ := not_forall.mp hNs
  obtain ⟨hq,hq₂⟩ := Classical.not_imp.mp hbad
  have hq₂ : q^2 ∣ x * invP p x := by rw [sq]; exact not_not.mp hq₂
  have hq₃ := survive_dvd hx hq hq₂
  have hq₄ : q ∣ x ∧ q ∣ invP p x := by
    rcases (AS.sq_dvd_mul hq).mp hq₂ with h|h|h
    · rw [sq] at h
      exact (Nat.squarefree_iff_prime_squarefree.mp h₁ q hq h).elim
    · rw [sq] at h
      exact (Nat.squarefree_iff_prime_squarefree.mp h₂ q hq h).elim
    · exact h
  have hm : x ∈ sharedSet p q := mem_filter.mpr ⟨hx',hq₄⟩
  by_cases hq₅ : q ≤ 997
  · have hmem : q ∈ smallP := by
      rw [smallP,mem_filter,Nat.mem_primesLE]
      exact ⟨⟨hq₅,hq⟩,hq₃⟩
    left
    rw [mem_biUnion]
    exact ⟨q,hmem,hm⟩
  right
  have hq₆ : 1000 ≤ q := by
    by_contra! hn
    rcases (by omega : q = 998 ∨ q = 999) with h|h <;> subst q
    · exact (Nat.not_prime_mul (a := 2) (b := 499) (by decide) (by decide)) hq
    · exact (Nat.not_prime_mul (a := 3) (b := 333) (by decide) (by decide)) hq
  by_cases hq₇ : (q:ℝ) ≤ 12*√(p:ℝ)
  · have ha : q ∈ Nat.primesLE ⌊12*√(p:ℝ)⌋₊ := Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff (by positivity)).mpr hq₇,hq⟩
    rcases le_or_gt (q:ℝ) (√(p:ℝ) / 12) with h|h
    · exact .inl (mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨ha,hq₆,h⟩,hm⟩)
    · exact .inr (.inl (mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨ha,h⟩,
        mem_filter.mpr ⟨hx',hq₄.1,hq₄.2,h₁,h₂⟩⟩))
  · exact .inr (.inr (mem_filter.mpr ⟨hx',q,hq,lt_of_not_ge hq₇,hq₄⟩))

lemma count_cover (H : ¬ ∃ x : ℕ, 1 < x ∧ x < p ∧ Squarefree (x * invP p x)) :
    (survivors p).card ≤ 1 + ((squareBad p).card + ((squareBad p).card +
      ((∑ q ∈ smallP, shared p q) + ((∑ q ∈ primeA √(p:ℝ), shared p q) +
         ((∑ q ∈ primeB √(p:ℝ), sfShared p q) + (largeSet p).card))))) := by
  refine (card_le_card (cover H)).trans ?_
  refine (card_union_le _ _).trans (Nat.add_le_add (by simp) ?_)
  refine (card_union_le _ _).trans (Nat.add_le_add (le_refl _) ?_)
  refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
  refine (card_union_le _ _).trans (Nat.add_le_add (card_biUnion_le (t := sharedSet p)) ?_)
  refine (card_union_le _ _).trans (Nat.add_le_add (card_biUnion_le (t := sharedSet p)) ?_)
  exact (card_union_le _ _).trans (Nat.add_le_add (card_biUnion_le (t := midSet p)) (le_refl _))

lemma sharedA (K : AFK p)
    (tail : ∀ n : ℕ, (∑ q ∈ (Nat.primesLE n).filter (fun q => 1000 ≤ q),
      1 / (q:ℝ)^2) ≤ 0.00015) :
    (∑ q ∈ primeA √(p:ℝ), (shared p q:ℝ)/p) ≤
      0.00375 + 2.5 * ((primeA √(p:ℝ)).card:ℝ)/√(p:ℝ) := by
  let s := √(p:ℝ)
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : s ≤ (p:ℝ) := (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  have htail : (∑ q ∈ primeA s, 1 / (q:ℝ)^2) ≤ 0.00015 := by
    refine le_trans ?_ (tail ⌊12*s⌋₊)
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨hm,hl,_⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hm,hl⟩
    · intros; positivity
  calc
    _ ≤ ∑ q ∈ primeA s, (25 * (1/(q:ℝ)^2) + 2.5/s) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨_,hn,hl⟩ := mem_filter.mp hq
      have hlt : q < p := by
        change (q:ℝ) ≤ s/12 at hl
        exact_mod_cast (by linarith : (q:ℝ) < p)
      apply (af_shared K q (by omega) hlt 4 (by norm_num) le_rfl).trans_eq
      unfold s
      ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      change _ ≤ 0.00375 + 2.5 * ((primeA s).card:ℝ)/s
      rw [← mul_div_assoc _ (2.5:ℝ), mul_comm _ (2.5:ℝ)]
      linarith only [htail]

end AF

open AF in
theorem af_finish {p : ℕ} [Fact p.Prime] (K : AFK p) (h : 1212153856 ≤ p)
    (tail : ∀ n : ℕ, (∑ q ∈ (Nat.primesLE n).filter (fun q => 1000 ≤ q), 1 / (q:ℝ)^2) ≤ 0.00015)
    (small : (∀ q : ℕ, 53 ≤ q → q < p → ∀ δ : ℝ, 0 < δ → δ ≤ 4 →
        (shared p q:ℝ) / p ≤ (1+δ)^2 / (q:ℝ)^2 + 2*(1+1/δ) / Real.sqrt p) →
        (∑ q ∈ (Nat.primesLE 997).filter (fun q => 53 ≤ q), (shared p q : ℝ) / p) ≤ 0.028)
    (square : (((Finset.Ico 1 p).filter (fun x =>
      ∃ q : ℕ, q.Prime ∧ 53 ≤ q ∧ q^2 ∣ x)).card : ℝ) / p ≤ 0.00391)
    (mid : ∀ q ∈ primeB (Real.sqrt p), (sfShared p q:ℝ) / p ≤ midCost (Real.sqrt p) q)
    (large : (((Finset.Ico 1 p).filter (fun x =>
      ∃ q : ℕ, q.Prime ∧ 12 * Real.sqrt p < (q:ℝ) ∧
        q ∣ x ∧ q ∣ invP p x)).card : ℝ) / p ≤ 1/144) :
    ∃ x : ℕ, 1 < x ∧ x < p ∧ Squarefree (x * invP p x) := by
  have hp : p.Prime := Fact.out
  have hp' : (1212153856:ℝ) ≤ p := by exact_mod_cast h
  have hs : 34816 ≤ √(p:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [hp'])
  have hone : 1 / (p:ℝ) ≤ 0.00001 := by
    rw [div_le_iff₀ (by positivity : 0 < (p:ℝ))]
    linarith only [hp']
  have h₀ : 0.1089 ≤ ((survivors p).card : ℝ) / p := as_sieve hp h (af_rect K h)
  have h₁ : (∑ q ∈ smallP, (shared p q : ℝ) / p) ≤ 0.028 := small (af_shared K)
  have ha := sharedA K tail
  have hmid := sum_le_sum mid
  have hcost := prime_cost_bound hs
  change ((squareBad p).card : ℝ) / p ≤ 0.00391 at square
  change ((largeSet p).card : ℝ) / p ≤ 1/144 at large
  by_contra H
  have hr := div_le_div_of_nonneg_right
    ((Nat.cast_le (α := ℝ)).mpr (count_cover H)) (Nat.cast_nonneg (α := ℝ) p)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sum, add_div, Finset.sum_div] at hr
  linarith only [hr, h₀, hone, square, h₁, ha, hmid, hcost, large]

end Brennan
end

end

/-! ## A primorial and candidate modular inverses -/

section

namespace Brennan

def aptU : Nat := 0x5ffa2bad4ea35a04327da80510a0f881646a47a75969c3b945c8e9522b2061dcb451dabd24fb2d6801e6381c36dee9569c3c504b10f2cee045ed71e339ac972cee688c7307d728eaa30064c689f6b4a3cbf86fc15ac3e9c53d4979b510a203d9fbd16e8e95521adc2e769d5b2521197dec038475f99bdd51384f1c798857164d2d96e98ae22acfb7d265015663c7c0a18985ee0b572d79f33b0362174aa177b393418b3f4de82b84c0c862bbc615c8e9119274f91b691dd411094a8f7f28eadd7a631c5630c99e37e72e68304239d68512e36938ce9d194a2aec74f303e055c66929c91d841f20223ecf61ef37e01ce18c55f91f4b8c0b9e747eeae9e62ea636bcfe7c5ef9963bf0029efbf1db10abe8412756595847eacce0ce6a2faaa4e91a364e78637781afc8c8936be524556fddd3800d88d2841e320fb0042bdf29dc74e95463c3c1d0409ae7c68c0bd7b76087923391071ee5a3fe90cf9e60e3dcaa1922c92811bd14d2ce1439f61f6dd19cc1c75c179cac2bae6d94cff694c53a87b8e1c972051c2cd0b15f1cc5018aad164720b7810aef0930819e79512e9d6dd97b9a04ac147b6ac8001e66d0a09838d8ad25b88de1cc8339069d743a49f847ebed2e26c041c4d1036761cbf38855e21ed804219845fafb068554c80e092a5862869c6d70ca7ed81922e936de433cb874b6d21a99fcd595e4fc4c9cc31fc24e78483bc712bd9fb5a456fe307fe5001f2f5920d54a5f91f528e69cd2e4e5f10d06eb23495a346e32a8f068fab67a59848b66f93657aa838bb43771d61a4ec66e3d33d364dc162db635e4e2d41ba4d0676acdf88406e29fc62c554e690aedf5712335e26f0445368e1e20fcc78b7e688bab4e08c312c4224e649ac809d14293a8d507e0b7eb3d6e2feaa4c2787f110b2d7b2f30c840738d2a5036b77cecf75a42b64ac92ee46032eca3bd8f818eec4579a6513efbd0aff4f9039894265fb344ffe3fce1ed7546cd371e125eab19558ea7b407ca3ed23b7c7e620f9a58d08ae5210e2bd66cc08967d418755fa0d0905377a313614fdd0f65e775b6f2920dd675b2b3e528fd47d7397721a5abdd78b96b7f3333c2fd7ef960ef2d9608c4e12f6d108a8e21435e8e9625c7d9f1523e15aae6b12118bd2769433c3859cdbf3914305defbc0b697f6d7544fc8285a6c73ccd01dcf50d1d2abdb895dc43501aafd7aa956dc86beaaaf7c1c2620fb898f8e3daa4999296a2ad9d156c6658123ee9c1e176334d51bfb324a56cf96d04fd98551f73ab8ed58bdcd7302ea7faa2db3a59264e4ef95b5fc19bc52f9bf3e301d5e7495676f21ac1a6c4d559736aea364aeae585d06173a0ec39401542615cb2dccf72f6f28190d829567ee10aa2857cea784476652dc97664a0113041d3c2db3e59304443bb7ff6187bb74da965b77630962b1e15f52733f339edeb79a720e78e85472be4794d547750f86b32d635b8afd594ef36ccb7b824ada73883ea2fe4f699a5ddcc79c6d2ba5aed22736bd9e76470871f08d54856cdda78c9c2e949a18f2b9763036551f010fc7c8aca95d23e3a20ae7e8137910f5398dee1fbbf5b0dca316cf5c1b8d389fe168f5165872a32830f8fbef3467e35eb120f78a7a1dc75fe55cdd420889240bfc188e9d01e9574f69a7e5b6e5ffddc010787f178dc7bd6f9c9284367b14fcaae69bb178a0f55115c596aafae28c1109fbd8929ea4ecf101b41c0c2bca6d0a0cdec36f32c63e478eff00d6a0a9b72c2d475a04fd6bb09941093c9ed57c2850e76a8c127dbcc7f095306c4ebeb82ab2418548ca5b581579f550fda7488ec8446a68b99ae0a7bd97618dff22e84133e839a3854b34a4bf609561f31cc02747d6a8a5e7832132480fd9f770cc079aa73659267b076245b03c08de616b53ea0a26a1945f93213d4026efc487aedfa75e8322d9a3027c7ea36506e309d36a426b5d33720004c4f491100ad6dcb99ea121687a32667b11077322435660d7467979e455b0382e963d769def4c4976f47fb62c24cbb8b2365104a77b2ddd24be97ed2c476b294282485fe7278b80042d5ddc6fb7921aad40c234b73784db7113ae81b7077a7fa5c2d6e0e7ffcb87d18454fd37aea2420102900ce305c67785cdd843fc6d464c679dc429aabb90b0fc5a001e1a6e2c02862c849c8e0ab975d7ad281f41e7582de111d5aa8e20606cd1ce35faa4c9bcd73d7488619282b110e7b32686bfd9d1da022eae02f25140770c2119da55f309cd49c365c56a263d633b1c2db127f2bd5a0f724875cb4d50112554b8cff93200ee28c726cf421f25c3e5c255b1ab41ee41063bc27a10380b6deef8724c830e6e1d127f25d4b90714fb22f0318e9ba60be9baff96575a1782019572601a4c9a9de182e66987e9ab127fdb56d60070873035ded72ab02adcd871206159b55a8339ab2e18c3217a4efd476c84ca83e77faea6fcd2dfb531b97b106d4be290422d031ce4cf41bff81e32514a3499e117315865c590ec7532ce2f01032e9074775432df7a54a8ca43c653f09859c1525a482f789dd535ab417003ddd2078b9ef5f792d21d9b121e07a126594777635e3adcbe098566caf81283243843564a0c75d3db5a21218e760e90e7430d882b27d056eb5b40a9e95d5af602c221eb263c0e2f4d92403b0686c61c4dc781286ed0aeef8e3e8d316a7193d3b9dd14e700778a56dcf11409750d1d1c7dec4b1206c6cfb699fd9798dc76008a54b10d1058580084b521bef07949657efe929bc02210ab52278f8738a3c77f6a9ce2fb5b0413e6a39683481befeab322a1023f31d1c00369363d6442966fecdb215426d47b2fac28ec73d273a6af7b3e29fffc329e48b9925f0de9a378f2dc19cd687daaef751c0d97675119f493492f232e802187e965112062773b64a44c99e61e66cbcbdd9f6f7fa57f7370b7eb82346ba4dcd0c13950267632539b567078d488d1a96562d094f58bea92da8157959fee309602208aa411fd8b9f38aad362ce27a613a02939fd9a5dd77719d06b0fddc6975404c1c7b34a17fe98c4ca22393d6b0148f3a1ddb48e63ade13c3efb778229b6aeb7675c819d50f8a0a2f4e76fe0d48cf4f9bb7aea2e6e8cefa08fec4f2615eca86370c4acb8ca17c1d43afcb5f9b84aab024be7b1cfc4ab2c97d646e6b9a15967cca92a40d19437677669e8ec11e7690cbc965480635c419b64414eb4a4434deac0e0f6c9689eee5af6ca6959a67fb6dfc45f9de06dcc2a38e01e7b880ce151c8885aeb9e5b513fac57aa5dbb2ec8f92110b96347e5debd710929b15973f41e5cd33e59297fea93a0b45f173c9753fcdc33828271c2f9dd7e142ee045f09fe3e185ef0ecd7192239e683a57c5cfb9e25f5dc3bd9b8f6fc066d006f6abe78bbaa44dd140cfe03b6dc1b5e23ee8ce667f65be32928b5d9fa4492d308d570877efb55fe16ce00503e1bf6956629e5e0e328a9fb37950f72953b97fcd8a8bfcd51ef53786b0e9df1b82b51afde944e315fd1d3cc11c9742a7d7734ec8ad702561c51c7ae39d55218c3b23a5c0af2ac36f4275e6b1f3cde75290940e163c428cd66f1111ea6b0a82e733284829bb3fae1a7d6a75eae04d9b17b8d749d33cf113fb4db1e61178ee54029d620a268b3f008771cbc51da3016c7786ad811f2fb030578e126271d94a712a4ec0f6ad16bd1445dc5bd699f539abb661f9de42abf84370bfa39553f013c5cfad64b6605deb76f80960f5062248ab189f8eb1c6f7d01ac77ea88c2bc9218e45070f66aec323020e1cf916510049304c953e63dff6474a58f2d3fb4c9c373df453522cfa09eff6f2b9ab174d803694bcd1869b5c67a701078e6fe487b2bce0bd6b7f96bdfb1d9d7d22b2884220eddbf3fc5142788c7b2f54b7a636cbf417939ac3799186bf08c8cde9f7cf6161c7ea11460bbc72c979b654a485f29cb4ae63838b1a0bf624dc50791a8152e0dfbb7fd86fa7909e025ef1dacac38a6c3e4d2a3fa6816c4911c4086e9cb0f624c4aa278103c93d27fe69c2f1f11766b6995d443bed969bd049f0e3c7a1e82cee5e70414701984490c95631b5231eac7133637065dfaf508bee710869d51586fb32739257bb90b9223d7a561d43f72a0b74ec9ea5d12bd0fd763c84a17a3c9faf1b445c777123c03a1681822348b95f0e8c52f6b1227ec85297aca38fb55641b5f22059c383dab220e3dcb69db51670ff6aef897a5965e82b6834c0038f7ab4c6cfa3aa7e373ca49cc5087314768be5b8d5858216c959d67f0037792f06ec8293e77411782ea6f087c6c17f9b577ec89ceda7cb88efcc6f7513909f458c1c6a2cf010b1800e69daa1a6586e7c6d47ca4e8f53a933313bbcfa7b2a8f641902204fa98fd29f61f4093bc51082857197c40daa6346d5869c3a8065fda21cfbddb16ed1087d1d2b8efb07bd2fa8f748eca86a2b2e5dc1b20f902b240892520ff335ef2664239b349a92741d273641e640b77a1ed2bb81aef87c69d453543408dd783ff72e809a68288dbf1fa0d99de6d98f913aab9db760b10bf739b49bf703c417bce3c63a522f5c0305e84ce4c755b1f9755c513f7f99b1e1ff00de2d19361a58d42e96b41c40dcf0a3a876f20780047afd000bbf1e61574568730692829b58f180089a4de0ea339c4840aad6c517e269ecb3036eebffaa19ebf039b990b924299310edf4be97c58b150596bf30c84b8bb6a27a21a22b1b901f45c4107af5a1620094443d404a93cdf142ebe32ecfff812a6020fd1db4124a2a2784a1893ba98f715dbbe3a3724a0cb9aa912212ee6511ce527c7050b350f1f8e41670c3fd6a1627a64dc0ead5eb4cbdc68ec613ae2a3cf647e91ae16698e2e07547e4a3288f64aa9ae8e33ece554d6087c25f52f7ca4588aaeefd92ee2d48ca6a3c0b44755a80a8659aebf4930d94638556e399ce516f4eb934d894d08faecb9bb22cdfca0428e941d962736abdd0ef300b1de958196f25b7fbde635e4db0cf4c26ceeb0348b928ca8b6e4c0e9b7e7e7a2a88760e7ffd532439da9900be1a2182b198a07aa55593637901fbdbad4dbe549bca9dda9347dc9ad533b5c9bd4b40d774b5bbde0057d9521748fd8387c2c6078143f7311a8ae37c8477154ae71e1464b330320c4d00356658d317f3e7264260d423b33256128a57a63007413cdc5361262d246a2a4662aaa43b779f342e5b0ae849f948a79e88e216d501727a5da7b407bba7136c396c34990a465566816d637fa9deaa176beda8fc41335a6072e9ab887b174bdc1927ea65dea778bdc14d9be61994bb75fb0eebd1c8d7d1efc1888d2d43b575928c784cb39ffdf98d0ca1aeea66a77508d165c41281affd39b78053affc8059e7d3545e211460562637ed263195b647f256701c23042acfa77984a485204c5c03ff6beb44ddfcaa3052809d3c0f6bb3458aae2633789d69e04b5d8bef0fd3e33aa4f5e4bf42b9c259572295bd17dee69a5dcfd95111fcd2a22b35aa6e0e97090f01c87becaa0b2050f9a1b23c3b8890a8264226bcf69c46d57d6dfc56285fe798892a9346ecf53efe533616e90d980a43dc5d3248b9b2e5250941f7a45050c0090bade2a8748fa53eab924939ef966c434c3e289d56cea316612c6a93916957b79cba71491f44b88327148a278aac64668e37bfe8e84dc21c55898488098b2aaab605ec863784c696cf7c15efbbcae986983c35113a5ebdeed43424a5bca08edc9aa2d7ea288713c1d2ffd696062f7e26889de7739e05fec3a2d90e14f42831fff082bf575c96247871cda3dc64dbff6710220ab45eb4f326d5212f97a61be38b872fda7259ed6040c82c1e8a4cd11ce78862eedb37df0a478680458fbcc9525ddd9e10fa0c59f64b52c163a295c45fd8d793e3a10fcc86d90357471b2ca1555fc819debf0731c2adaf823df232b937eb301459c31f95383c67fbe3b5ccff9982c02799e97dda63630eb11c0f568197d4f61d6cc7705c0339aba7f4e1fd97ef30b078de3c99fcce317b0d29e355feb4353b604e7b6f4ca2ec265786b137c8a2eb232352df43b257ea9120b18875298146449283685bd406b1682d802bdf31543deeee24e25534ba5af1a82e231e08408ba92baecfa90ab87bd92b25d048ccd9637620d55e12aaa17aebacc8054532b05a26fc2ac57c591b5697e6b2c984acb22742132f84615c74d5e2f85fe3243b979b9cfeb7816db8f284d67ebb8169a1641588590e9c39c2a70d47ebb643fe520d88ddbdcee75341cfd6cf9d7d7ace664d55b51d0ff65de714ba802744180dc106989adc71165b1bb53e99e4498a301fed19a1819c9f84d4a4c25273e9e5411822f51315e20a751d072cace5936ffb280aac42cd97f0bbbc678597d64e460e01ca0a18eda94bab35941dc4c1f5c1afa7d6c583fcc02887f820b9b1b0efa682cab79d4c01749fe1cc2021fd1b903656a89946c1f041cfcc6e90b3c64cc4d4e8406fdff1283824fbf085136e3c74f1a11c98fa1c4f0d2eef4ff370f28fd99900c2eb1ab4a00cb26c606cc263d90442ac64566d56e28c48d88d54182890d8a7cc31346ee14457d9bf593904945f6c2b98e9a09da8b9fe5431bb4280f0956afafc9a68a18e6282d54716f27802000bb3ce9902df771f263b0745c0795d5570ba830b8b61b9d9a0e3ec5fb4ddc886672d2a4bb917e9f7eb8865ffee133fa09997189f423f11df0e962b780f38d7eeaf9c140e1a6afa77bf61155a643392a1e6832c220e21ea4b6f53f524e9e18dcfa10504b3e3efbe3f6108207178750e3ce66edd660e23ad15eb1e0b0d75bbb9a6971d181ce6cbe1e2bff84693ad55864d303890a756e7481f90f01846e692a92a940c3fa54a499be34086a46dd332de054b7234e581c48c1b8c47ed1ef040dce1d8f05ee79c5494b7508df4179c4069979c705b96021825f1e4a9ccd2cbea8e660befaaf595d17dca0051c56ed96259f0c34f0f7edd748e2eebeb78af4c2425cadbc55e774f1a7f5565288c0953bd6f40c57aeafaa0e952ca6948a58abcee25330a69fef2d4e190a29bdba6ae7be26abb2c63f6decb80f357dfb943ed124fd42cc716a1164457ea6af845de0bf7452cfbaeba802045ec40914827d8e5fc621b183e2528dbdaf132a7dfd35948c0ae9f453b17e66141ff047f74b9a83e6101406b9c55594293c4b847e587c51d01308f0251d31f325f350a9367850d6e4633a47017979601e1cce155d9dd358e00a3d134d1a3aab6f8d807ff6cf4461bcd1632ef3ead0964dd39afd9f984c53dc30fd8121e0271f907108c192fb99c33c2c44509272479feae46630eb76dcc63e80aae7e9557892b3fcd2c7bb22c7c238a631a65bde3ceb07f9f011222608bf39a37b0fc310050710bcd549ef767f25152dde712c3d4f82fed65a2098ddbf7277b00bbadc81280f5c49a4d6256509a076c53482648cce25aa2c191c9e98497f253a23ff1579b6c150d0b800bb4048f31673a3f636bc17689bf22c5bbcef2cd4f27779c3d27e9926666c3df354811f6baea1932c73d89d2b755e474c72a561a841028cf4d4e2dcdc8271e28045cf7030a4f6ea382032c7d1312a6f9a4931e1e61637d4227c9d3916b010888d7218978bc251ea1debf96701b274337001105c1605c6c34ad4f3d83328ac4db18ba0d62a73cf8b0b461f153a5bf1e1dc6fdd33efae820d5ada69c194a73bcc809d28f202db46e78fc23aec9f871f068c89485373c2376808ee45082c326f4d87a4c4b6ef0ffba3aa0105c6b03998dd5c207185f48c4e6e63c3be86cbb6d6e28ffcfd1f09fcd18493bf6678de7601be77a5d37390a78bc890eb39cb4b6f0c47ff021d3a308f1bb470161ed540f375655e89e4ba5a5eab57dbd9072c0ca2c7b231ecb5cd0cf07a1231b98de57b7f258215ae7fcd8db04ca4fa9acfa7b49dd2dd1eee953a9f119c847e229e3eecb1d825ee7ef66ada2e6618bd758ecd093f03949ae207dfa8ab7de1dbb7195772a35b6788a9a77dc8cfd252d3c7b40f58601de184fe4e33bd1be23139deddd851fb0b709899c557ce08be9d4afacde5e5f8508acba619df8e6ed138a253c571c0e9d9c71c4b7f99d1ee9a705b606596dde932b31d79b7521ed6ce12a20fca304b8a652014e3a5452d1d70de95d1eba154365fff6fc1011ef7ca8e5fe6a109e20a4173f9918c3a68626416bf9c5b0a94a37908f3ba810c8e4e968f0778fd98258b8b8f346700c89001d726d56fb73dc9d3cbba4d1208c01f73ec2065ce539bd6ff996759d4a35bd51767a9373745fa06387a12ea6fb859cb2c601c2cd8615f08a82aec3addd0110d581a96db0b3cb39808bba18f1ab61568be2960c4641d245dc1568ac6348dcf3843c7b3665556847c8fe0ffaec3002c493d9495c380199b13aa7bf900d11f0305f6b9c6a45b371bf8437edc73aa16d29379c2691dd1109d5255c024e2d8da3932334e85754169ac4927cc8af1f80efaa04ebb7b1efce49fca2c5c64dc3ef9120c6df5a7cd70737c7d223f6977ea127a3e5f31d0445232e310642772ce18f622c4d846b85cce11d211b0ed19cbf2deebb1acc4c9c48672a3792fa35e7dd6d2b5f3b30445a475603dcdda179c093deacd8f71d36a48ba43e08036cc6b0f4aaf6a237e68bed05d94b90b59a8b2e16700d8a01649c83e2762ae132fe435fbada501a19c38fe22a78c68c42e5540092e5b9f68fd0309ccf1aef2d4fdbf1e407a1f13f5468c9c0cfc8c62f0adb18484dbb5d91d150b6ccf3c57d6fe416feddd440503b4b9a1447b938e6990e4d217d498ccb4064c637bcb18595b9ab8246712d2bb9069ea2b02f1b8c43211b637cee2127799e9d51ccc4ccb3c6f87ab50559be364346c49a72c3c598f9c1cd79afa812bde64123248ae2e444223ef29eba3bf96578f57e02fa3d72516fc9b2bf5280debc1b5e0af763f63459d93e061d78aaaf3bf78a0714e0bcfb1a03063a65c9a20ed1daa0f18f89d0494e4c75c7d520d39407608f475ab468f8116110e1f9a77b27145ab71ae06ce7689485a01577a38be07dbcad44fe121705f4921fd49e404bb24e62d6ef068ad91ae16eb5f8f55f282062d50dccea18984554f4141bd295454b298a468e2f92cc82e9d62bce8be68975d74ec198a7a2844ffa4f94de1849a14752911c85412d1d506d6e6ed28525ab641a4996ecaafe26190486581bcb1bcf3cb136060d1cf649c121e3041d84257c90af17cb514276aeb0e39339c746a739bf4a769bc5a7e27165d6f39b142745274e9c672453cddb3b613cf227f66c20316e45ee72beb7e5ac8bd69c19591e9d1a669837533f3852bbd841dec4c8e41cc32fe17acefb26fe57fa91321ad113872406db3eb72697544c7df709b9129944b9d99f6afe904181d5ec61d05e73eef170db7e46d264b1380c4189a0ca5e76a0b5b8712964064fd41bf706d9c834905d23a31ab5a039385d38e370fec63df0b86d876ebe3aaf011d3fdf93d7c663519737d32d71f7b5af4044a91d2c5c7eb0625886edca8a0295f4d2e8ead2b0d290b3b855d3e49880286cf720e5076299a10a7dc43cc6bd236fb47d28e5d249171be047fd000e89d08e065521e65955aacb118e071ca3193352072047c6ad97e92f7cf9d1a00384573de2440e946288cb2e8274539139d594a2116f747ccb03274763151adeeb946fefb4ee0ee85a4099f7152be87640163fcdb9a5769aa0cd19c16d8ea5ab883787ecdcd4531363c7f853b9206eeec6a5dad41afe757bccfc7b3c8a4f94b4218c9091ac1b2114aca5a45ee1d8feb57c66db2d467aed04c9310b5a1720d737ea1cc136bbbf6c8e629fd440f8457ba1ee728e72d8fcfa674b6a502d04b38175386a87cc0ad07ad08254be0108873dac1f80fdb92c69db8f9a80caec42c07145635efdf670dcaa89029a48e81cb3072ddc031307d743127ca6d484ee4bbbb657a00381de992c3d8ce01f68fb6ae1957190717e37b9bea454092e69ea72c8c13f2840d4a41d2b70e039b85f8d9219cefdc7dc90d2a516e8008a27ddb2f06c11614b70371fee3ddc84c9aab34d681f63b34a0dc81e82fad464cf2a0a734504d4f0263cd8c5d4c621363e3426b7af3ec4dc0a04ddc3d98ede9c6deec4d1afcd2a7e7861bcba72019f0b84d97b37154b1c7a7f456a6ac499098771214675670ee34af1171384552842583461ad35c0afcd1421a42059b9ed0786b99288dd516d132e8bcf6793908487ed8f15c8446cc35030749312b14445ed1dc6fc94f4e52eaee65d4c63155761c90d4e81c70d1f92d0339637eb3cf0d15d9c8464df9c87777f38a80aca3ba790f4d08da4390997ed24bbae43ae989d6758ac0cc3234dcac8443e80f0c512899f6ec2ecf425cc29107a3a2f1099feac2204aa9c11317e127d80255943855167bbbb4bbfee78b559d1eeb4611ec6cf7432c2505b396f5cc3788b78cb2003a1f2686834c3f791d6ef37d7a875575e09eb77ae4a0adfdea7a6efbad193079a7f8366b1566be8ab2f1f2aa63b8ba9a4db0b3b1b099a4947562e342d77498f17e4c1b7550c20b47e05cc851e31d5aeb576249787e8ed07f62f4dcef0fe457bb9fd85d6697f98e5ba5d4d9e221b06f6594ef7d83b7b34a3a310151e436f2ab06fe3b47ffa750d0c5e0f456db3de45a064af194eae3e37fc01e4d00da7157a89bac83da0d6547cc569da6f3ce41be8f48c546daf2d6b060ae0e1ac66e9ee2e1eaf767577242fbc7bfd0d4a0fcea6bb5e0f816e84ddda33f7c54f714f0c389877c8f91485e7bed31701a1a1bef244bdd508b48ed7bc3292f0f45948a0edbe8573a9269d1c79f662caf407f02ee57374a76b2e719a43e51f3e409d5c7d944e1e9598b488499c065159bd11f3754acfe44d913b25f40a8f35e1740d6e5badfecaf067c0e7396f19ae0559cf5db3ab5c24082268e2f274b1d514489b4de0aa446d48aed8dc94051e4c520c6cb49b3123a6a6fe47f1d540c0e654b3eb951874b7ad7f70ed85e27140e5900477de94222517f9632127f567e1af1412b6a897f8252ccceeba8736b2b7681a25f953488bdc5622b843f02711c5f5c6861488ea927ac20d6ede2379f97250840262f9f42dd7402bc99e7d61879d8ea2882d60da8c3c38c556c8be30ac86d396b71b16bd07480f60ab462a7a9e6008438bf4d8602e474b6e62698169243159ae0a717f309878119fed2f8db42f4d345fa1d861e12585ee2f731083db9f378e2ed0e5fa84a42981dc87c5761d4919d7fc43c667974700a2b82a5306dddf637e207c5b2c539de8c9f7af4b34ecfc1bdd1b697d24e85d3161951d728f773b1c84355c7811013fbcbec1f9329b6c72797b751e0c27026d9e434e51733eb0593231d259a4ab6aa41db3b64f9c91b6ef40a8d76c7ba514d5f76fac515962098494dd56d43a0af0d9f646650b4adac58f84577f68aaa95cb7fa88086dd5c0d8332914540b022ae16fb55c4bd65b10abf012d9dd9e362a2f33fe071af582c27cf6ac35bc9bb4ce5cfd3c9543560635857fd8e9ab02089b535fb9a2e2223131755e4aa139cd964a6bdd430d8ff1bb2ca504fcda20d47bbfe1c710204bc0d8c36094a55e4194f41dce95652f26b25fa25fe5c03e0b68158a39d20a04f8c0bf8497d4ab20157a7536f56e07620fdfaacd310a6b4a8e4fb3276eaf487a43e463bdd2dcf8e04838d0374ec52d81933b477a083e26ce37349090be0a3a862193744955857d0bdab339d87b185b9af67742cbc313828b1e8831f7f30522f668a3bb56c3cc45f5e7d48885e56a13b14bebbd82e1fa500aea45aa3584e2c740821ba4e9c45c655f9c5e6c71ae910f725efd9d7166306e1fc103767696c10cf8bb78ef69cbd294c45d87b03457e66716208ca251241e4277dff8c17f6af7c2ee19eda81b4e9bfc21ec7b68a2d1dcdba5a0e69e6be76ee51e5449c39e083666111640781a348d4e512104e488a3a9e85e1f58fe25e65eff4e42545f71d69c92d2b71ea3948f4af7e5bd5a1f3cd87f0bb474896b623f48b6328e2430df70a4eed5d6d36d0a922f8400d5ca70cf7edbf46802a05121b5ebb4f80ea9056f4bbd6cfe621839eafc9773ae3b66899edb16b7ed7ff3063bcceb868bcb4643afdf1e880de5be407f84b779cc85a3237fdc48819a20aa9b4cb6c8c9b75667bc0584f134beaef3e96a9403040132e505aca4a04b7dc294fb31aff3e0a23eaca698f111022ef05257776d52ff949730e4bd8fa5807d1e976468380bf090a52200cb28c821698ecb99e5badd6648c4887eaadbfa42bd927c1d014fb4ad0b5b2a6ce423a7253f9b5664cdb4e0e5108f51cb5544d75be698ce676313193113f22af8b3fdf9f7c689f4ad492ad508518c345709834e3def26fad6ad474cdceb194360ba7a87a6595d80a7f09d2e75dfdb2f9ad89569462b3e8162912d3aaf8ef65cb641b6efec746405420d3228d2d7d090701b55e76c87eebc70579a83e429524be664c10411d4e76497d13afda0a2299ba17e6da685aeeb1607a0bc6fd6820d663635e58d2789ada460562e1a314f03bc4d7e842de1c1518cdc73f70115e669988cb5e0e55b9449ebeb9afbf762cc82e4ac84fe6272564e9eb62f1a1eff3989200b4ed2eae16853e14d7cac2cb9e8af564e705c899a499b452ebfc419980100c708bd00cd0f633c773abeabf35a5d70186c63c7e43b9a4cdbcba1be99f047fa2e53e7194af3247bd2f9f0556a06346f296717812f635203e24408a4525cfaacbfadf3d30f38384d95e301b287f62f0a593210f673f78df0d44a9e6d09e3791c4e42dcc562aeaca2aa77fb0a491aa87f47f947aa83be3a46cf7d09ad14f6c8b50cecb5a4f03d027f10e1e1c9356133e963d65777954e26dc3d58be0652a42a6b8381c01ce55f7435e6957fe9b1951e2c01539292497f59fb074bbcc98e82375e4d40ce89ae9a0dd12f4799e343f73444c8ccb0680706c95628a086bcf01aea3265f17ade8a07c1905040316753b2661465ca91485d2d14a8480fd2add5b7d0be99f5d3105d8473f432b87543790083a7da9b6d5d084938c926d61703c722f3eeb6a279f148e762ed9c88c3c18d382515b0b5a63fa01c2d607eb06aafd35c8aef247bab1a6082bfe329ef8a94b636cd8660499fec8e09cf14250c964f80d497182a3e1989f6d5b78389e96ea85d7b67842680ebfde46d978dd8ba33fe97652396c14b532c9c387fb3630fc5e5678b5ed7c7bfed5c237170fea0f758670280d371d67b47ff6c50f1289dc736f801c4b8819531600c41726e0a40810db7e86ee49b3d6c4daf2a063ee207934cad84db0e010a78152feb8f1c9e9eb48ced9c4323aa960a32eb01b5b1c4db2b7d5abbacba7f46241a3023c08bd70bf283b7e3027ed6c2d3e06388ce14992eedd21cc5943a5c795c890b677b71597deeee39957e8362b47e8c74e58039b4e0e175a54a853bbd049ac964ebc6c458e4c5dfd65c68d36a0987d913d406d59a6db74d437fd5290a6c7acb8382b835a730684a58bd3c4809b6ec21de46ac5da55ee4612c16364fd89a85f8a06aea34eca714489d44eeda6239b6b8d8c85900d2575c9140503ef21f897eaf5e80e3ee40ddce6f1d1f35934dc2b542cc28253e6dc9d971b6460ce85b8cea1a833baa3ce78c6f78ce290f88d7d37a053e1d51419a3ea3b1687cd818de85e2f3ed21478d687f609009061ce21b768cff47ed9647c60ef12cfd28b82e7f1aaefeeb29e126845d2369e4f01a6a21be63f7d3e07d18096be3e26ba8a06defdc28ce90b0576f57984d6db477d3bec4d697eff34e9fb36a378a0d9ab2796eb4a036fb35624112388ffd6252adf53942d3bba3ed321d65d3d8205fd45263102fede7b00950516228a8b5318ee29c51c2fbe2d624016c296d3cb42adf941ef555ac38e8d6feaa55def4b89b7d1b10e303298e24743275c58fd6c7b472e5d6b74787cd826f18125f8bfe5268872732cf77f7e99862d7d4564805fd28235890ae2f70d4ce1d3d88ba74e03c717de6f513f5c7e2c3fd41c76ae63a1091924cb17727c194a30fdf5056c9f3ac939129c3770400479b158d7403721c7a12ee81ca453affe24fc1b42fe3e5de0b6240d0eadb2d04ad34ab86c33ba8b6e1b1f9125ae8c1456ba0950b716c12a33900c8fbcfffc4eec6b4ca0c4a2fdc33e0ca0deeff01cb5e7f5291eb6185aee662027e4ad95ef3f2b329aaa3719d6eff1b01c6294c5721d57ae41fc0f604bd5a98b8ebaa4b7c751600aeaf097146938e8b901f6bbf88af531c7db6da7e7c9d26f95b53c57006a53d940c3e94a8f9638ace9ba7769569add350952cf6a3c8974a47104439be8a9cd7789a456aad434a5ba4aad4667093b914c954f0b5260222c7d1e48b7d4ad7ea09016666c11499e4083dcb31e16fd98af93f7987e7735119e73c0082d88c63ed0613f3baa6efca9cc1369d6a8e262c30b580aff74296d5d386697c8d1398b1f3b8d1eb025cb4cacefa83b7cb9cfc5d2f3a9bead719d03c4742930a773d0556e9533e11dc6688cea408114ecad5cbc87430ae4913bdd0680399c643a54d5e117d796bc5b860c33a6d558ffae0ff7a98f87d04f3544d6b472bd33bd10a0ae5800f24cc14e73573f2163ef753d6c3e9f361cb02e3153f0d652eada6ad61e776166a7dd1d43bce16179efb3a29ccfd8f1e842818c1788915aaeae0635c8dec3aecbb0bdec7d9ba08045ca0f3b91224093ab06dd6390d42f2213079760afd19ad1c18e4101e432e5d19def57c791865dcb02e6050671ac11bdbd4c52cdc7d4e0f5d4f87ff4e7a734cb3ed0f0fbf4dec2d69f553a2316f75c763327695ee1c87d8ef13900be669dcb36bc400fbb57fcad39f5f3152b0e8cf519c7f63d3694e7050c6b8b564269aa42964d89c4a71dd3b9412c5a344846bebc1dedbe7e17801c8d2f2129c9b4185b26b120b579fd0612051adcc8937fd016f1dc6c9d89a483bf045436f32300f12ef53e981bb07c50453cbc1f4352c9ebe1a7f05a555614adc6d47d85e51df5acebeb66c4d6b26f8d01f1bde67486592d8eb646ac81d67f6cc2fcbacbd2034e3090ca0709f0defba2d8e94c81c99362ebe0aaaaf4d7cbca108cfd75d7029a113095c3a17a05490ab5cb0dadec734e2ffacc5fbb743b98a704060b628458fe930a6073b0f7a9b056312ccc3d6c919571e596c6a7df8c4b4fee8dd6cf4e40d5d48ef9e100e6f5a6f8b2280e5f7a4d48f6ac7260567183248d027a672db86cb695a9b92c5a0b6a9482c4a9961456c4b7de6ddbf5cbb897bf9411739edc4f5ec8a1faa424bd09310ef27e86a1bc3642efe1f5a121be175d6b68d4c2e1c56a51a63972543aa32aa967715b26e39b72b8d9b4f60a91ceaa3da5fdae47b8dbf6e56a6eda40e1943ae5e8d71346f278b7a5e5dcdeb7220ca27388fa608ebf5644ad1bdc5d445e1ba1d32d83902837c6e900fbe932bf2ba71b84753f5149b03b735c1a8cc37c9b79c7f4881d28c319e25edea46f2ac6986ae907a7e595d4fe151609e19069211c9c0a88ae4c65b32f71b183c391f83f781d869568b67774927c72de71c98157cbdf2d3b56de569418d23b0004d8f09ace0b7684d6f9ad4433cc7ca471a8bdbd4b4b396fabd9db448e983e8a699949e10e6f18118c5f04fc90b150309dfe40fbb7cfae057e99a9d6e508c9449c59c5e6d133620934577a470e006bf7454b79a11d6fe232ab7dbc83296d7d31414a85ef055fd79f665dfd9001f68acf97920d0c7ec01f12ad24af68ba7988f4305b82925e68442dbb69ac7e07a5c295121537ad12ce64949ca350873a0ddae726610f46a6ccaaee0d89514c3c7d964d642359323bafa732fd39861d0eb1792cb5d29e9e67379ab2631571661028a6b32ab7b7d2fb3d5162a5061eede9ad2ab2dc8e75fd7d3cff6cb209f86ee322af01c03c19d03647cf1718e0235d0c08d1f74437b0147672b4feeef311e62b36896284066c4913c9ed12b956bd0e3b486025c292f26d6f706d211e64f3648c91ea63cff91046ed3a7257dd3d2c6873fb6614dda46ca626c88faa5ea793a7ce0712bd77a7445bd51c6dbcbe3b736bcd969d4bcad019007cf738549e1c6f90c535800790e11eee6215bf8052a61fa4db261f3b36bb0f6f44ff84a683eefdb679bbc6af3c4ff74d491b9b814c8e7f37690fdbf01fbadd989e6019ad978e5121e26b1d4bdc4c1f5faf1c533656b9c17ac5c31f5dfed3785a71b14c2f29245951b253afa2cdb6866f51245ad6fe690393515f129558b049272cacd52f412ea20600a51100e6d528fd7d37f683377a2e69dd36ec3ebd87ffd278bb948075eff51477404104643c1736a28839f8369b185349d5a8e10d9f9688c74ed10848442f5155d128f36b8b1e5088dd7c74fd63ec6e66d2de68956234e899b1136d1d9ddabb35a70690b71fe5d362e89f09f8c0e5f1337ea83369888b726806add4c2bd94e81b7baf9f4dc348d70db03998bc14b59daa253693293a11d1fec6b242000da70dfaec80aafa0154ce2ea8d922bfd94cdd67796c5a24bc7ac91f11e00f639ef1d034a0409e285823e7893bf9ba5f9e14adcb84611c7a08d9aec66ecf48d15cf65f008f32c0c3b0cb9e40db87cba1517256cc1d2

def aptS (n : Nat) : Bool :=
  let g := n.gcd aptU
  Nat.beq ((n.div g).gcd g) 1

def aptTry (p a t : Nat) : Bool :=
  let k := Nat.land (Nat.shiftRight t (Nat.mul 7 (p.mod a))) 127
  let n := (p.mul k).succ
  !(Nat.beq (n.mod (a.mul a)) 0) && aptS (n.div a) && Nat.beq (n.mod a) 0 && Nat.ble k (a.pred)

def aptRest : List (Nat × Nat) :=
  [(5,0x10608200),
   (7,0x4205040c300),
   (11,0x430406241080e14500),
   (13,0x10e2450816082830818600),
   (17,0x11218687061478218385041620800),
   (19,0x450d0a1080b1844107100c78e0c24900),
   (23,0x46080c3820a064839504402941a4c4911e2cb00),
   (29,0x11e28b060a6458d06208893608a0c2a688120860b872638e00),
   (31,0x48151064d09081ce111a30a1d042c9921c0cc1b2c14317143cf00),
   (37,0x12664e0f3e40721346d1141014398460869e4074883142c2172a18b091849200),
   (41,0x12a38fa10e192204a3cc13062c91d203538238646173c98b113410485468840a3651400),
   (43,0x4b1d166922536606842429417469862238a410f127c288280d0994e789900c1c8a01c55500),
   (47,0x4c10184c41b0c5509e0875296069110550247ad048130754345ac322892b2238d29289ce233e5d700),
   (53,0x136494201298a062074fb126b851906384305279511660920b2e302ad4ec8e2b0e8821630957a11eb0a8d4669a00),
   (59,0x4f141e305114ab832b0ac9304601cb9c06b59924068ca326e4128308909b52207383e91a0b6e544b620d469654c57ac4e75d00),
   (61,0x13ea5731668cba26ec9c2f60e551222b5d203220e166cd0c287608aa5121d3a16a90e8320b159308347051618da6342860f2879e00),
   (67,0x512d226dc30543d7bd387cc092a114bc72420231ced885189530d59041176c74f377c48435400d98a0e69fae74ad2270c51a19262d4322c86100),
   (71,0x521824e463d122200d0c2e11350b820f40b152206d94b242c56b72870bc504c15b32068b262a788c44a74da7710cc9f6815e41741dfbe14ec7355e8e300),
   (73,0x14ac5bac7a560412c521ad5e9d02b8ac858714da32676b9e44708481f74c2382323d539504428d363918326fe13e2e10f294468e066acc4096830e923092400),
   (79,0x5435284212214b042443248ba0a38b190900937704e6296078eb354303c616bda4d046d04413221a538c989f4c0de1730f47cb6ce60ca2af832e571d1c55a35fbb349e700),
   (83,0x551c2ac870c6894cc40e8034834b1e236c111415a2882806fd24b1b38b133c25dc23744138226253580f42c610bca50570e4a624c679d605d3b917359cc1ee971f8f150be6ea6900),
   (89,0x15a7a1921ece70a1345a308c193950b2d891aa7cd3930851ab065e01b6e717cda4422cc6a76b827890694921c62a7a89f198559736710503f74124281d52232a64d4a5114278b4d2a39676b2c00),
   (97,0x163064a7a23aab688d6c8f0e36da836b9125969aec27049a576f22f3228f5f152e148c78762b452702f824338e0b1278d50b92a623493578332a852d9ea4f847659e3f6719c86a96a908587558ca641d1840c3000),
   (101,0x1668a651227532db6b9dc6826c986924304d2e5a861463e9878161e31066abc710e5845b2bdf0916ad421c60a23d756ae276c310355974f0e9789a291a96f12ad082159f38c05aa72fd29490faa6e29c3f9150a1986cb200),
   (103,0x5a4534fab3b1a5cfcb56228b77585fa686dac89928422ab88278a3a67235a69c9a5ab88d8cc15dc39b14a265048ca8f5cbc807b7302928552014640e74aba6238b7b8e31ebc398a482a032d605afbc392285a58454cd44cf300),
   (107,0x5b2436ac92e86325a71284bb2aefc33eb6ce48e747a30482c0ca6c236ab40744f8bc6be785b5603a93b4c79547a4148ad70c4e8590991cc71e08c130d686e5af0a8b49daace966b1ba89c105b9561473525628882fa87b660508ed7500)]

def apTest (p : Nat) : Bool :=
  bif Nat.beq (p.gcd aptU) 1 then
    (Nat.beq (p.mod 4) 1 && aptS (p.succ.div 2)) || aptTry p 3 0x4100 || aptRest.any (fun e => aptTry p e.1 e.2)
  else true
end Brennan

end

/-! ## The scalar squarefree test -/

section

namespace Brennan

/-- The smallest factor test only needs to see 255! at this size. -/
def aptPrime (n : ℕ) : Bool :=
  bif Nat.ble n 255 then Nat.ble 2 n && Nat.beq n.minFac n
  else Nat.beq (n.gcd (Nat.factorial 255)) 1

def aptOdd (x : ℕ) : ℕ :=
  let n := (x.add x).succ
  bif Nat.beq x 0 then 2 else bif aptPrime n then n else 1

/-- Balanced product over odd candidates. The slot for 1 supplies the missing prime 2. -/
def aptProduct : ℕ → ℕ → ℕ
  | 0, t => aptOdd t
  | k+1, t => (aptProduct k t).mul (aptProduct k (t.add (Nat.shiftLeft 1 k)))

theorem aptU_eq_product : aptU = aptProduct 15 0 := by decide +kernel

open Finset

theorem aptPrime_spec (n : ℕ) (h : n < 65536) : aptPrime n = true ↔ n.Prime := by
  simp only [aptPrime, Bool.cond_eq_ite, Nat.ble_eq]
  split
  · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.prime_def_minFac]
  · rename_i h₀
    simp only [Nat.beq_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro hm
      by_contra hc
      have hm' : 256 ≤ n.minFac := by omega
      have he := Nat.mul_le_mul hm' hm'
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hc
      rw [pow_two] at hs
      omega
    · intro hp
      rw [hp.minFac_eq]
      omega

theorem aptOdd_spec (t : ℕ) (h : t + 1 ≤ 32768) :
    primorial (2 * (t + 1)) = primorial (2*t) * aptOdd t := by
  by_cases ht : t = 0
  · subst t
    decide +kernel
  rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega,
    primorial_succ (by omega) ⟨t,rfl⟩]
  have h₁ : aptOdd t = if (2*t+1).Prime then 2*t+1 else 1 := by
    change (bif Nat.beq t 0 then 2 else bif aptPrime (t+t+1) then t+t+1 else 1) = _
    simp only [Bool.cond_eq_ite, Nat.beq_eq, if_neg ht, ← two_mul,
      aptPrime_spec _ (by omega : 2*t+1 < 65536)]
  rw [h₁, primorial_eq_prod_primesLE, primorial_eq_prod_primesLE, Nat.primesLE_succ]
  by_cases hp : (2*t+1).Prime
  · rw [if_pos hp, if_pos hp, prod_insert (Nat.notMem_primesLE _), mul_comm]
  · simp [hp]

theorem aptProduct_spec (k t : ℕ) (h : t + 2^k ≤ 32768) :
    primorial (2 * (t + 2 ^ k)) = primorial (2*t) * aptProduct k t := by
  induction k generalizing t with
  | zero => simpa only [pow_zero, aptProduct] using aptOdd_spec t h
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, ← Nat.add_assoc] at *
    have h₁ := ih t ((Nat.le_add_right _ _).trans h)
    have h₂ := ih (t+2^k) h
    rw [h₂, h₁, aptProduct, Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul]
    exact Nat.mul_assoc _ _ _

theorem aptU_eq : aptU = primorial 65535 := by
  have h := aptProduct_spec 15 0 (by decide)
  rw [show 2*(0+2^15:ℕ) = 65535+1 by decide, Nat.mul_zero] at h
  rw [primorial_zero] at h
  exact aptU_eq_product.trans ((Nat.one_mul _).symm.trans
    (h.symm.trans (primorial_succ (n := 65535) (by decide) ⟨32767, rfl⟩)))

/-- If q² divides n then q ≤ 65535. Such q divides the squarefree part g
selected by the gcd, so n is squarefree exactly when n/g is coprime to g. -/
theorem aptS_iff {n : ℕ} (hn : 0 < n) (hu : n < 2^32) : aptS n = true ↔ Squarefree n := by
  let g := n.gcd aptU
  have hd : g ∣ n := Nat.gcd_dvd_left _ _
  have hs : Squarefree g := by
    apply Squarefree.squarefree_of_dvd (Nat.gcd_dvd_right n aptU)
    rw [aptU_eq]
    exact squarefree_primorial _
  change Nat.beq ((n/g).gcd g) 1 = true ↔ _
  rw [Nat.beq_eq]
  change (n/g).Coprime g ↔ _
  constructor
  · intro hc
    have hs' : Squarefree (n/g) := by
      refine Nat.squarefree_iff_prime_squarefree.mpr fun q hq hd' => ?_
      have hqn := hd'.trans (Nat.div_dvd_of_dvd hd)
      have hlt : q ≤ 65535 := by
        by_contra h
        have h' : 65536 ≤ q := by omega
        have hb := (Nat.mul_le_mul h' h').trans (Nat.le_of_dvd hn hqn)
        omega
      have hqg : q ∣ g := by
        apply Nat.dvd_gcd ((dvd_mul_right _ _).trans hqn)
        rw [aptU_eq]
        exact hq.dvd_primorial_iff.mpr hlt
      exact hq.not_dvd_one (hc ▸ Nat.dvd_gcd ((dvd_mul_right _ _).trans hd') hqg)
    simpa only [Nat.div_mul_cancel hd] using (Nat.squarefree_mul hc).mpr ⟨hs',hs⟩
  · intro hs'
    exact Nat.coprime_of_squarefree_mul (by rw [Nat.div_mul_cancel hd]; exact hs')

def aptGoal (p : ℕ) : Prop :=
  ∃ a b : ℕ, 1 < a ∧ a < p ∧ 0 < b ∧ b < p ∧ a*b ≡ 1 [MOD p] ∧ Squarefree (a*b)

theorem aptPair {p a k : ℕ} (hlo : 255 < p) (hu : p < 2^32)
    (ha : a.Prime) (hap : a ≤ 107) (hk : k < a) (hd : a ∣ p*k+1)
    (hn : ¬ a*a ∣ p*k+1) (hs : aptS ((p*k+1)/a) = true) : aptGoal p := by
  let b := (p*k+1)/a
  have hm : a*b = p*k+1 := Nat.mul_div_cancel' hd
  have hb : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hm
    omega
  have hbp : b < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    have ht := Nat.mul_le_mul_left p hk
    rw [Nat.mul_succ] at ht
    rw [hm, mul_comm a]
    omega
  have hc : a.Coprime b := by
    apply ha.coprime_iff_not_dvd.mpr
    intro h
    apply hn
    rw [← hm]
    exact Nat.mul_dvd_mul_left _ h
  refine ⟨a,b,ha.one_lt,by omega,hb,hbp,?_,?_⟩
  · rw [hm, add_comm, Nat.add_modulus_mul_modEq_iff]
  · exact (Nat.squarefree_mul hc).mpr ⟨ha.prime.squarefree,
      (aptS_iff hb (hbp.trans hu)).mp hs⟩

/-- The entry extracted from the table is checked for both size and divisibility. -/
theorem aptTry_spec {p a t : ℕ} (hlo : 255 < p) (hu : p < 2^32)
    (ha : a.Prime) (hap : a ≤ 107) (ok : aptTry p a t = true) : aptGoal p := by
  let k := Nat.land (Nat.shiftRight t (Nat.mul 7 (p.mod a))) 127
  change (!(Nat.beq ((p*k+1) % (a*a)) 0) && aptS ((p*k+1)/a) &&
    Nat.beq ((p*k+1)%a) 0 && Nat.ble k a.pred) = true at ok
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, and_assoc] at ok
  obtain ⟨hn,hs,hd,hk⟩ := ok
  refine aptPair hlo hu ha hap ?_ (Nat.dvd_iff_mod_eq_zero.mpr hd) ?_ hs
  · exact lt_of_le_of_lt hk (Nat.pred_lt ha.ne_zero)
  · intro h
    rw [Nat.dvd_iff_mod_eq_zero.mp h] at hn
    contradiction

theorem aptRest_spec : ∀ e ∈ aptRest, e.1.Prime ∧ e.1 ≤ 107 := by decide +kernel

theorem apTest_spec {p : ℕ} (hp : p.Prime) (hlo : 65536 < p) (hu : p < 2^32)
    (ok : apTest p = true) :
    ∃ a b : ℕ, 1 < a ∧ a < p ∧ 0 < b ∧ b < p ∧ a*b ≡ 1 [MOD p] ∧ Squarefree (a*b) := by
  have hcop : p.gcd aptU = 1 := by
    apply hp.coprime_iff_not_dvd.mpr
    rw [aptU_eq, hp.dvd_primorial_iff]
    omega
  have h255 : 255 < p := by omega
  change aptGoal p
  simp only [apTest, Bool.cond_eq_ite, Nat.beq_eq, if_pos hcop,
    Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, or_assoc] at ok
  rcases ok with ⟨h,hs⟩ | ht | ⟨e,he,ht⟩
  · change p % 4 = 1 at h
    refine aptPair (k := 1) h255 hu Nat.prime_two (by decide) (by decide) ?_ ?_ ?_
    · rw [mul_one]
      omega
    · rw [mul_one]
      omega
    · rw [mul_one]
      exact hs
  · exact aptTry_spec h255 hu Nat.prime_three (by decide) ht
  · exact aptTry_spec h255 hu (aptRest_spec e he).1 (aptRest_spec e he).2 ht

end Brennan

end

/-! ## Primes from 257 to 65536 -/

section

namespace Brennan

/-- At most 65535, primality can be tested by the small-factor check in
`aptPrime`. Keep the original trial division proof up to 255. -/
def awTest (p : ℕ) : Bool :=
  Nat.ble p 255 || !aptPrime p || aptTry p 2 128 || aptTry p 3 0x4100 ||
    aptRest.any (fun e => aptTry p e.1 e.2)

def awBlock : ℕ → ℕ → Bool
  | 0, t => awTest (t.add t).succ
  | k+1, t => awBlock k t && awBlock k (t.add (Nat.shiftLeft 1 k))

theorem awBlock_spec (k t i : ℕ) (ok : awBlock k t = true)
    (hl : t ≤ i) (hu : i < t + 2^k) : awTest (2*i+1) = true := by
  induction k generalizing t with
  | zero =>
    have he : i = t := by simp only [pow_zero] at hu; omega
    subst i
    rw [two_mul]
    exact ok
  | succ k ih =>
    rw [awBlock, Bool.and_eq_true, Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul] at ok
    rw [pow_succ, Nat.mul_two] at hu
    rcases lt_or_ge i (t + 2^k) with hi|hi
    · exact ih t ok.1 hl hi
    · exact ih (t + 2^k) ok.2 hi (by omega)

theorem awSmall_OK : awBlock 15 0 = true := by decide +kernel

theorem awSmallPair (p : ℕ) (hp : p.Prime) (hl : 255 < p) (hu : p ≤ 65536) :
    aptGoal p := by
  have hodd := hp.odd_of_ne_two (by omega)
  have hu' : p < 2^32 := by omega
  obtain ⟨i, hi⟩ := hodd
  have hp' : p < 65536 := by omega
  have ok := awBlock_spec 15 0 i awSmall_OK (by omega) (by omega)
  rw [show 2*i+1 = p by omega] at ok
  have hpr := (aptPrime_spec p hp').mpr hp
  simp only [awTest, Bool.or_eq_true, Nat.ble_eq, hpr, List.any_eq_true, or_assoc,
    Nat.not_le.mpr hl, Bool.not_true, Bool.false_eq_true, false_or] at ok
  rcases ok with h | h | ⟨e, he, h⟩
  · exact aptTry_spec hl hu' Nat.prime_two (by decide) h
  · exact aptTry_spec hl hu' Nat.prime_three (by decide) h
  · exact aptTry_spec hl hu' (aptRest_spec e he).1 (aptRest_spec e he).2 h

end Brennan

end

/-! ## Reduction to the inverse-pair theorem -/

section

-- Reduction from the LTS Wiki, omitting the optional eventuality results.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/reductions/oeis-a359505.R1.lean (via LTS Wiki)
/-! In Brennan's sequence the least product is bounded above by any squarefree
integer greater than one, congruent to one modulo the least missing prime p,
whose prime factors are all smaller than p. If the witness is at most p²,
two distinct missing prime factors of the selected product minus one are
impossible. A squarefree p+1 gives such a witness immediately. -/

namespace OMA.R_oeis_a359505_R1
open OMA.S_oeis_a359505

/-- Short squarefree representatives for small missing primes. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 65536 → p ≠ 11 → ¬ Squarefree (p+1) →
  ∃ w : ℕ, 1 < w ∧ w ≤ p*p ∧ p ∣ w-1 ∧ Squarefree w ∧
    ∀ q ∈ w.primeFactors, q < p

/-- Short squarefree representatives for larger missing primes. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 65536 < p → ¬ Squarefree (p+1) →
  ∃ w : ℕ, 1 < w ∧ w ≤ p*p ∧ p ∣ w-1 ∧ Squarefree w ∧
    ∀ q ∈ w.primeFactors, q < p

theorem plus_one_witness (p : ℕ) (hp : p.Prime) (h₅ : 5 ≤ p) :
    ∀ q ∈ (p+1).primeFactors, q < p := by
  intro q hq
  obtain ⟨hprime,hdvd,_⟩ := Nat.mem_primeFactors.mp hq
  have h₂ : 2 ∣ p+1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  obtain ⟨k,hk⟩ := h₂
  have hk' : p+1 = 2*k := hk
  rw [hk'] at hdvd
  rcases hprime.dvd_mul.mp hdvd with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  · have := Nat.le_of_dvd (by omega : 0 < k) h
    omega

theorem card_of_chosen_le (S : Finset ℕ) (p : ℕ)
    (hprevious : ∀ q : ℕ, q.Prime → q < p → q ∈ S) (hle : chosenP S ≤ p*p) :
    (((chosenP S-1).primeFactors).filter (fun q => q ∉ S)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha',haS⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb',hbS⟩ := Finset.mem_filter.mp hb
  obtain ⟨hap,had,hn⟩ := Nat.mem_primeFactors.mp ha'
  obtain ⟨hbp,hbd,_⟩ := Nat.mem_primeFactors.mp hb'
  have hpa : p ≤ a := by by_contra! h; exact haS (hprevious _ hap h)
  have hpb : p ≤ b := by by_contra! h; exact hbS (hprevious _ hbp h)
  by_contra hne
  have hc : a.Coprime b := (Nat.coprime_primes hap hbp).mpr hne
  have hprod := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (hc.mul_dvd_of_dvd_of_dvd had hbd)
  have hlow := Nat.mul_le_mul hpa hpb
  omega

theorem short_witness_bound (S : Finset ℕ) (p w : ℕ) (hp : p.Prime) (hmiss : p ∉ S)
    (hprevious : ∀ q : ℕ, q.Prime → q < p → q ∈ S)
    (hw : 1 < w) (hwp : w ≤ p*p) (hd : p ∣ w-1) (hsq : Squarefree w)
    (hsmall : ∀ q ∈ w.primeFactors, q < p) :
    chosenP S ≤ w ∧ (((chosenP S-1).primeFactors).filter (fun q => q ∉ S)).card ≤ 1 := by
  have hsubset : w.primeFactors ⊆ S := by
    intro q hq
    exact hprevious q (Nat.prime_of_mem_primeFactors hq) (hsmall q hq)
  have hle : chosenP S ≤ w := by
    apply Nat.sInf_le
    refine ⟨⟨w.primeFactors, Finset.mem_powerset.mpr hsubset,
      Nat.nonempty_primeFactors.mpr hw, Nat.prod_primeFactors_of_squarefree hsq⟩,p,hp,hd,hmiss⟩
  exact ⟨hle,card_of_chosen_le S p hprevious (hle.trans hwp)⟩

/-- Eleven needs a witness that depends on whether thirteen has already appeared. -/
theorem eleven_case (S : Finset ℕ) (hmiss : 11 ∉ S)
    (hprevious : ∀ q : ℕ, q.Prime → q < 11 → q ∈ S) :
    (((chosenP S-1).primeFactors).filter (fun q => q ∉ S)).card ≤ 1 := by
  have h2 := hprevious 2 (by decide) (by decide)
  have h3 := hprevious 3 (by decide) (by decide)
  have h7 := hprevious 7 (by decide) (by decide)
  apply card_of_chosen_le S 11 hprevious
  by_cases h13 : 13 ∈ S
  · have hle : chosenP S ≤ 78 := by
      apply Nat.sInf_le
      refine ⟨⟨{2,3,13}, Finset.mem_powerset.mpr ?_, by decide, by decide⟩,
        11, by decide, by decide, hmiss⟩
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    omega
  · have hle : chosenP S ≤ 14 := by
      apply Nat.sInf_le
      refine ⟨⟨{2,7}, Finset.mem_powerset.mpr ?_, by decide, by decide⟩,
        13, by decide, by decide, h13⟩
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    omega

private theorem least_missing (S : Finset ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ ∀ q : ℕ, q.Prime → q < p → q ∈ S := by
  have ex : ∃ p : ℕ, p.Prime ∧ p ∉ S := by
    obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (S.sup id+1)
    refine ⟨p,hprime,?_⟩
    intro hmem
    have h := Finset.le_sup (s := S) (f := id) hmem
    change p ≤ S.sup id at h
    omega
  classical
  let p := Nat.find ex
  obtain ⟨hprime,hmissing⟩ := Nat.find_spec ex
  refine ⟨p,hprime,hmissing,?_⟩
  intro q hq hlt
  by_contra hmem
  exact (Nat.not_le_of_gt hlt) (Nat.find_min' ex ⟨hq,hmem⟩)

private theorem subset_product_gt_one {T : Finset ℕ} (hn : T.Nonempty)
    (hpr : ∀ q ∈ T, Nat.Prime q) : 1 < ∏ q ∈ T, q := by
  obtain ⟨a,ha⟩ := hn
  have pos : 0 < ∏ q ∈ T, q := Finset.prod_pos fun q hq => (hpr q hq).pos
  exact lt_of_lt_of_le (hpr a ha).one_lt (Nat.le_of_dvd pos (Finset.dvd_prod_of_mem id ha))

private theorem next_properties (S : Finset ℕ) (hthree : 3 ∈ S) (hpr : ∀ q ∈ S, Nat.Prime q) :
    (OMA.S_oeis_a359505.next S).Prime ∧ OMA.S_oeis_a359505.next S ∉ S ∧
      OMA.S_oeis_a359505.next S < chosenP S := by
  let W := ∏ q ∈ S, q
  have pos : 0 < W := Finset.prod_pos fun q hq => (hpr q hq).pos
  have h3 : 3 ≤ W := Nat.le_of_dvd pos (Finset.dvd_prod_of_mem id hthree)
  obtain ⟨q,hq,hdq⟩ := Nat.exists_prime_and_dvd (n := W-1) (by omega)
  have outside : q ∉ S := by
    intro h
    have d : q ∣ W := Finset.dvd_prod_of_mem id h
    have d1 := Nat.dvd_sub d hdq
    rw [show W-(W-1)=1 by omega, Nat.dvd_one] at d1
    exact hq.ne_one d1
  have hc : (∃ T ∈ S.powerset, T.Nonempty ∧ ∏ x ∈ T, x = chosenP S) ∧
      ∃ q, q.Prime ∧ q ∣ chosenP S-1 ∧ q ∉ S :=
    Nat.sInf_mem (s := {P : ℕ | (∃ T ∈ S.powerset, T.Nonempty ∧ ∏ x ∈ T, x = P) ∧
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ P-1 ∧ p ∉ S})
      ⟨W,⟨S,Finset.mem_powerset.mpr (by rfl),⟨3,hthree⟩,rfl⟩,q,hq,hdq,outside⟩
  obtain ⟨⟨T,hsub,hne,hprod⟩,hex⟩ := hc
  have hlo : 1 < chosenP S := hprod ▸ subset_product_gt_one hne
    (fun a ha => hpr a (Finset.mem_powerset.mp hsub ha))
  have hn : (OMA.S_oeis_a359505.next S).Prime ∧ OMA.S_oeis_a359505.next S ∣ chosenP S-1 ∧
      OMA.S_oeis_a359505.next S ∉ S :=
    Nat.sInf_mem (s := {p : ℕ | Nat.Prime p ∧ p ∣ chosenP S-1 ∧ p ∉ S}) hex
  have hle := Nat.le_of_dvd (by omega : 0 < chosenP S-1) hn.2.1
  exact ⟨hn.1,hn.2.2,by omega⟩

private theorem seq_prime (k : ℕ) : 3 ∈ A k ∧ ∀ q ∈ A k, Nat.Prime q := by
  induction k with
  | zero =>
    refine ⟨by simp [A], ?_⟩
    intro q hq
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> decide
  | succ k ih =>
    refine ⟨Finset.mem_insert_of_mem ih.1, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact (next_properties _ ih.1 ih.2).1
    · exact ih.2 q h

private theorem A_mono : Monotone A :=
  monotone_nat_of_le_succ fun _ => Finset.subset_insert _ _

theorem fromWit : H1 → H2 → ∀ k : ℕ,
    (((chosenP (A k) - 1).primeFactors).filter (fun p => p ∉ A k)).card ≤ 1 := by
  intro h₁ h₂ k
  let S := A k
  obtain ⟨p,hprime,hmissing,hprevious⟩ := least_missing S
  have h5 : 5 ≤ p := by
    have htwo : 2 ∈ S := A_mono (Nat.zero_le k) (by simp [A] : 2 ∈ A 0)
    have hthree : 3 ∈ S := (seq_prime k).1
    have lower := hprime.two_le
    change 2 ≤ p at lower
    change p ∉ S at hmissing
    by_contra! h
    interval_cases p <;> contradiction
  by_cases h11 : p = 11
  · exact eleven_case S (h11 ▸ hmissing) (h11 ▸ hprevious)
  have w : ∃ w : ℕ, 1 < w ∧ w ≤ p*p ∧ p ∣ w-1 ∧ Squarefree w ∧
      ∀ q ∈ w.primeFactors, q < p := by
    by_cases hs : Squarefree (p+1)
    · exact ⟨p+1,by omega,by nlinarith,by simp,hs,plus_one_witness p hprime h5⟩
    · by_cases hl : p ≤ 65536
      · exact h₁ p hprime h5 hl h11 hs
      · exact h₂ p hprime (by omega) hs
  obtain ⟨w,hw,hwp,hd,hsq,hsmall⟩ := w
  exact (short_witness_bound S p w hprime hmissing hprevious hw hwp hd hsq hsmall).2

end OMA.R_oeis_a359505_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/proofs/oeis-a359505.R1.H1.lean (via LTS Wiki)
-- Step oeis-a359505.R1.H1: hypothesis H1 of reduction oeis-a359505.R1
-- Adapted for the shorter range through 255. The source link preserves the original attribution.

/-!
The trial-division check below is retained for `5 ≤ n ≤ 255`, `n ≠ 11`. For each `n` a Bool checker
either finds a proper divisor `2 ≤ d < n` (so `n` is not prime), or finds `a` in a short list
of small numbers and `b = a ^ (n - 2) % n` with `a * b % n = 1`, `2 ≤ a < n`, `b < n`,
`gcd a b = 1` and `a`, `b` squarefree (trial division by `4`, `9` and `x * x` for
`x ≡ ±1 (mod 6)`). Then `w = a * b` satisfies `1 < w ≤ n * n`, `n ∣ w - 1`, `w` is squarefree,
and every prime factor divides `a` or `b`, hence is below `n`.
The larger inputs use `awSmallPair` and the primorial test instead.
(The hypothesis `¬ Squarefree (p + 1)` is not needed.)
-/

namespace OMA.A359505H1

theorem prime_mod {x : ℕ} (hx : x.Prime) (h5 : 5 ≤ x) : x % 2 = 1 ∧ x % 3 ≠ 0 := by
  constructor
  · by_contra h
    have := hx.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  · intro h
    have := hx.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega

/-- No `x * x` with `x ∈ {d, d + 2, d + 6, d + 8, …}` divides `b` (fuelled). -/
def sqLoop (b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if b < d * d then true else
      (b % (d * d) != 0) && (b % ((d + 2) * (d + 2)) != 0) && sqLoop b f (d + 6)

/-- Squarefreeness test for `0 < b < 2 ^ 16`. -/
def sqfB (b : ℕ) : Bool := Nat.blt 0 b && (b % 4 != 0) && (b % 9 != 0) && sqLoop b 100 5

theorem sqLoop_spec (b : ℕ) (hb : 0 < b) : ∀ f d, d % 6 = 5 → sqLoop b f d = true →
    ∀ x, x.Prime → d ≤ x → ¬ x * x ∣ b
  | 0, d, _, h => by simp [sqLoop] at h
  | f + 1, d, hd, h => by
    intro x hx hdx hdvd
    simp only [sqLoop] at h
    split_ifs at h with hlt
    · have := Nat.le_of_dvd hb hdvd
      have : d * d ≤ x * x := Nat.mul_le_mul hdx hdx
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨hx2, hx3⟩ := prime_mod hx (by omega)
      rcases Nat.eq_or_lt_of_le hdx with rfl | hlt'
      · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
      · by_cases he : x = d + 2
        · subst he; exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact sqLoop_spec b hb f (d + 6) (by omega) h3 x hx (by omega) hdvd

theorem sqfB_spec {b : ℕ} (h : sqfB b = true) : Squarefree b := by
  simp only [sqfB, Bool.and_eq_true, Nat.blt_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hb, h4⟩, h9⟩, hl⟩ := h
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  by_cases hx5 : 5 ≤ x
  · exact sqLoop_spec b hb 100 5 rfl hl x hx hx5 hdvd
  · have h2 := hx.two_le
    interval_cases x
    · exact h4 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact h9 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact absurd hx (by decide)

/-- `a ^ e % n` by binary exponentiation (fuelled; used only to propose `b`). -/
def pm (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | f + 1, e => if e = 0 then 1 % n else
      (pm n a f (e / 2) * pm n a f (e / 2) * (if e % 2 = 1 then a else 1)) % n

/-- `d` is a proper divisor of `n`. -/
def isDiv (n d : ℕ) : Bool := Nat.ble 2 d && Nat.blt d n && (n % d == 0)

theorem isDiv_spec {n d : ℕ} (h : isDiv n d = true) : ¬ n.Prime := by
  simp only [isDiv, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at h
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h.2) with h1 | h1 <;> omega

/-- Some proper divisor among `2, 3` and `d, d + 2, d + 6, …` while `d * d ≤ n` (fuelled). -/
def divLoop (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if n < d * d then false else isDiv n d || isDiv n (d + 2) || divLoop n f (d + 6)

theorem divLoop_spec (n : ℕ) : ∀ f d, divLoop n f d = true → ¬ n.Prime
  | 0, d, h => by simp [divLoop] at h
  | f + 1, d, h => by
    simp only [divLoop] at h
    split_ifs at h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact isDiv_spec h
    · exact isDiv_spec h
    · exact divLoop_spec n f (d + 6) h

/-- Validity of the pair `(a, b)` for `n`. -/
def pairOk (n a b : ℕ) : Bool :=
  Nat.ble 2 a && Nat.blt a n && Nat.blt b n && (Nat.gcd a b == 1) && (a * b % n == 1) &&
    sqfB a && sqfB b

def wit (n : ℕ) : List ℕ → Bool
  | [] => false
  | a :: as => pairOk n a (pm n a 20 (n - 2)) || wit n as

def A : List ℕ :=
  [2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31, 33, 34, 35, 37, 38, 39]

def good (n : ℕ) : Bool :=
  n == 11 || isDiv n 2 || isDiv n 3 || divLoop n 50 5 || wit n A

def allGood : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, n => good n && allGood k (n + 1)

theorem allGood_spec : ∀ k n, allGood k n = true → ∀ m, n ≤ m → m < n + k → good m = true
  | 0, n, _, m, h1, h2 => by omega
  | k + 1, n, h, m, h1, h2 => by
    simp only [allGood, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact allGood_spec k (n + 1) h.2 m h1 (by omega)

theorem c0 : allGood 251 5 = true := by decide +kernel

theorem good_all (n : ℕ) (h5 : 5 ≤ n) (h : n ≤ 255) : good n = true :=
  allGood_spec _ _ c0 n h5 (by omega)

theorem of_pair (n a b : ℕ) (_h5 : 5 ≤ n) (h : pairOk n a b = true) :
    ∃ w : ℕ, 1 < w ∧ w ≤ n * n ∧ n ∣ w - 1 ∧ Squarefree w ∧ ∀ q ∈ w.primeFactors, q < n := by
  simp only [pairOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha2, han⟩, hbn⟩, hg⟩, hm⟩, hsa⟩, hsb⟩ := h
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · rw [Nat.mul_zero, Nat.zero_mod] at hm; omega
    · exact h
  refine ⟨a * b, ?_, Nat.mul_le_mul han.le hbn.le, ?_, ?_, ?_⟩
  · have : 2 * 1 ≤ a * b := Nat.mul_le_mul ha2 hb0
    omega
  · have := Nat.mod_add_div (a * b) n
    rw [hm] at this
    exact ⟨(a * b) / n, by omega⟩
  · exact Nat.squarefree_mul_iff.mpr ⟨hg, sqfB_spec hsa, sqfB_spec hsb⟩
  · intro q hq
    obtain ⟨hqp, hqd, -⟩ := Nat.mem_primeFactors.mp hq
    rcases (Nat.Prime.dvd_mul hqp).mp hqd with h | h
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) han
    · exact lt_of_le_of_lt (Nat.le_of_dvd hb0 h) hbn

theorem of_wit (n : ℕ) (h5 : 5 ≤ n) : ∀ l, wit n l = true →
    ∃ w : ℕ, 1 < w ∧ w ≤ n * n ∧ n ∣ w - 1 ∧ Squarefree w ∧ ∀ q ∈ w.primeFactors, q < n
  | [], h => by simp [wit] at h
  | a :: as, h => by
    simp only [wit, Bool.or_eq_true] at h
    rcases h with h | h
    · exact of_pair n a _ h5 h
    · exact of_wit n h5 as h

end OMA.A359505H1

private theorem Brennan.awShort {p : ℕ} (hpair : Brennan.aptGoal p) :
    ∃ w : ℕ, 1 < w ∧ w ≤ p*p ∧ p ∣ w-1 ∧ Squarefree w ∧
    ∀ q ∈ w.primeFactors, q < p := by
  obtain ⟨a, b, ha, hap, hb, hbp, hm, hs⟩ := hpair
  have hab : 1 < a*b := by
    have : 2*1 ≤ a*b := Nat.mul_le_mul ha hb
    omega
  refine ⟨a*b, hab, Nat.mul_le_mul hap.le hbp.le, (Nat.modEq_iff_dvd' hab.le).mp hm.symm,
    hs, ?_⟩
  intro q hq
  obtain ⟨hqp, hd, -⟩ := Nat.mem_primeFactors.mp hq
  rcases hqp.dvd_mul.mp hd with hqa | hqb
  · exact (Nat.le_of_dvd (by omega) hqa).trans_lt hap
  · exact (Nat.le_of_dvd hb hqb).trans_lt hbp

open OMA.A359505H1 in
theorem Brennan.small_witnesses : OMA.R_oeis_a359505_R1.H1 := by
  intro p hp h5 h65 h11 _
  by_cases h255 : 255 < p
  · exact Brennan.awShort (Brennan.awSmallPair p hp h255 h65)
  have hg := good_all p h5 (by omega)
  simp only [good, Bool.or_eq_true, beq_iff_eq] at hg
  rcases hg with (((h | h) | h) | h) | h
  · exact absurd h h11
  · exact absurd hp (isDiv_spec h)
  · exact absurd hp (isDiv_spec h)
  · exact absurd hp (divLoop_spec p 50 5 h)
  · exact of_wit p h5 A h

open OMA.S_oeis_a359505 in
/-- Assemble the small, intermediate and large ranges for the least missing prime. -/
theorem Brennan.finish
    (finite : ∀ p : ℕ, p.Prime → 65536 < p → p < 1212153856 →
      ∃ a b : ℕ, 1 < a ∧ a < p ∧ 0 < b ∧ b < p ∧ a*b ≡ 1 [MOD p] ∧ Squarefree (a*b)) :
    ∀ k : ℕ,
    (((chosenP (A k) - 1).primeFactors).filter (fun p => p ∉ A k)).card ≤ 1 := by
  refine OMA.R_oeis_a359505_R1.fromWit Brennan.small_witnesses ?_
  intro p hp hp65 _
  have hpair : ∃ a b : ℕ, 1 < a ∧ a < p ∧ 0 < b ∧ b < p ∧ a*b ≡ 1 [MOD p] ∧
      Squarefree (a*b) := by
    rcases lt_or_ge p (1212153856) with h | h
    · exact finite p hp hp65 h
    · let : Fact p.Prime := ⟨hp⟩
      obtain ⟨x, hxl, hxu, hs⟩ := Brennan.af_finish (Brennan.afk_proved p) h
        Brennan.as_prime_tail (Brennan.as_shared_small h) (Brennan.as_square_loss hp)
        (fun _ hq => Brennan.awShared_le_midCost hp hq) (Brennan.at_large hp h)
      have hx : x ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨hxl.le, hxu⟩
      obtain ⟨hy, hm⟩ := Brennan.at_inv hp hx
      obtain ⟨hyl, hyu⟩ := Finset.mem_Ico.mp hy
      exact ⟨x, Brennan.invP p x, hxl, hxu, hyl, hyu, hm, hs⟩
  exact Brennan.awShort hpair

end

/-! ## Periodic divisibility masks -/

section

namespace Brennan

/-- Replicate a single period by doubling the covered width each round. -/
def fill (m : Nat) : Nat → Nat
  | 0 => 1
  | t+1 =>
    let a := fill m t
    a ||| (a <<< (m <<< t))

theorem fill_spec {m : Nat} (hm : 0 < m) (t i : Nat) :
    (fill m t).testBit i = true ↔ i < m * 2^t ∧ m ∣ i := by
  induction t generalizing i with
  | zero =>
    rw [fill, Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.pow_zero, Nat.mul_one]
    constructor
    · rintro rfl
      exact ⟨hm, Nat.dvd_zero _⟩
    · rintro ⟨hi,hd⟩
      apply Classical.byContradiction
      intro hn
      exact Nat.not_le.mpr hi (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
  | succ t ih =>
    rw [fill, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, ih, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    by_cases h : m * 2^t ≤ i
    · rw [Nat.dvd_sub_iff_left h (Nat.dvd_mul_right m _)]
      omega
    · omega

/-- The bit at index i records divisibility by m over w+m consecutive indices. -/
def pat (w m : Nat) : Nat :=
  fill m ((w/m + 1).log2 + 1) &&& ((1 <<< (w+m)) - 1)

theorem pat_spec {w m i : Nat} (hm : 0 < m) (hi : i < w + m) :
    (pat w m).testBit i = true ↔ m ∣ i := by
  have hb : i < m * 2^((w/m + 1).log2 + 1) := by
    have ht : w/m + 1 < 2^((w/m + 1).log2 + 1) := Nat.lt_log2_self
    have hu := Nat.mul_le_mul_left m (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ, Nat.mul_succ] at hu
    have hx := Nat.lt_mul_div_self_add (x := w) hm
    omega
  rw [pat, Nat.one_shiftLeft, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq, fill_spec hm, and_iff_left hi, and_iff_right hb]

theorem pat_lt {w m : Nat} : pat w m < 2^(w+m) := by
  rw [pat, Nat.one_shiftLeft]
  exact Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos _) (Nat.succ_pos _))

def hit (w m h : Nat) := pat w m >>> (h % m)

theorem hit_spec {w m h i : Nat} (hm : 0 < m) (hi : i < w) :
    (hit w m h).testBit i = true ↔ m ∣ i + h := by
  have hi' : h % m + i < w + m := by
    have := Nat.mod_lt h hm
    omega
  rw [hit, Nat.testBit_shiftRight, pat_spec hm hi', Nat.add_comm (h%m),
    Nat.dvd_iff_mod_eq_zero, Nat.add_mod_mod, Nat.dvd_iff_mod_eq_zero]

end Brennan

end

/-! ## Checking the remaining bits -/

section

namespace Brennan

/-- Visit precisely the nonempty parts of a block of 2^t bits.  Offsets count
odd candidates, so bit i in the current block represents 2*(o+i)+1. -/
def mRest : Nat → Nat → Nat → Bool
  | o, 0, z =>
    bif Nat.beq z 0 then true else
      let p := Nat.succ (Nat.mul 2 o)
      Nat.ble p 65536 || apTest p
  | o, t+1, z =>
    bif Nat.beq z 0 then true else
      let w := Nat.shiftLeft 1 t
      mRest o t (Nat.land z (Nat.pred (Nat.shiftLeft 1 w))) &&
        mRest (Nat.add o w) t (Nat.shiftRight z w)

theorem mRest_spec {o t z i : Nat} (ok : mRest o t z = true)
    (hi : i < 2^t) (hz : z.testBit i = true) (hlo : 65536 < 2*(o+i)+1) :
    apTest (2*(o+i)+1) = true := by
  induction t generalizing o z i with
  | zero =>
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    have hi0 : i = 0 := by omega
    subst i
    simp only [mRest, Bool.cond_eq_ite, Nat.beq_eq, if_neg hz0, Bool.or_eq_true,
      Nat.ble_eq] at ok
    exact ok.resolve_left (Nat.not_le.mpr hlo)
  | succ t ih =>
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    simp only [mRest, Bool.cond_eq_ite, Nat.beq_eq, if_neg hz0, Bool.and_eq_true,
      Nat.shiftLeft_eq', Nat.one_shiftLeft] at ok
    by_cases h : i < 2^t
    · refine ih ok.1 h ?_ hlo
      change (z &&& (2^(2^t) - 1)).testBit i = true
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hz, decide_eq_true h, Bool.and_true]
    · have he : 2^t + (i - 2^t) = i := Nat.add_sub_of_le (Nat.le_of_not_lt h)
      have hpos : i - 2^t < 2^t := by
        rw [Nat.pow_succ, Nat.mul_two] at hi
        omega
      have hbit : (z >>> (2^t)).testBit (i - 2^t) = true := by
        rw [Nat.testBit_shiftRight, he]
        exact hz
      rw [← he, ← Nat.add_assoc]
      apply ih ok.2 hpos hbit
      change 65536 < 2*((o+2^t)+(i-2^t))+1
      rw [Nat.add_assoc, he]
      exact hlo

end Brennan

end

/-! ## Reconstructing an inverse pair -/

section

namespace Brennan

/-- A large prime square dividing the product would have to divide the second
factor, which is below p. The small prime squares are covered by the scalar test. -/
theorem mFinish {p k d : ℕ} (hp : p.Prime) (hlo : 65536 < p) (hu : p < 2^32)
    (hk : 0 < k) (hk₁ : k < d) (hd : d ≤ 400) (hv : d ∣ k*p+1)
    (good : ∀ q : ℕ, q.Prime → q < 65536 → q^2 ∣ k*p+1 → apTest p = true) :
    ∃ a b : ℕ, 1 < a ∧ a < p ∧ 0 < b ∧ b < p ∧ a*b ≡ 1 [MOD p] ∧ Squarefree (a*b) := by
  by_cases ht : apTest p = true
  · exact apTest_spec hp hlo hu ht
  let b := (k*p+1)/d
  have hm : d*b = k*p+1 := Nat.mul_div_cancel' hv
  have hb : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hm
    omega
  have hbp : b < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    have h := Nat.mul_le_mul_right p hk₁
    rw [Nat.succ_mul] at h
    rw [hm]
    omega
  refine ⟨d,b,by omega,by omega,hb,hbp,?_,?_⟩
  · rw [hm, add_comm, Nat.add_mul_modulus_modEq_iff]
  · refine Nat.squarefree_iff_prime_squarefree.mpr fun q hq hq₂ => ?_
    by_cases hs : q < 65536
    · exact ht (good q hq hs (by rw [pow_two, ← hm]; exact hq₂))
    have hc : q.Coprime d :=
      hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hdiv : q*q ∣ b := (hc.mul_left hc).dvd_of_dvd_mul_left hq₂
    have hq' : 65536 ≤ q := Nat.le_of_not_lt hs
    have hbound := (Nat.mul_le_mul hq' hq').trans (Nat.le_of_dvd hb hdiv)
    omega

end Brennan

end

/-! ## Blocks of consecutive odd numbers -/

section

namespace Brennan

abbrev MSet := List (Nat × Nat)
abbrev MRow := Nat × MSet × MSet

def mOr (w o : Nat) : MSet → Nat
  | [] => 0
  | (m,h) :: t => Nat.lor (hit w m (Nat.add o h)) (mOr w o t)

def mFull (w : Nat) := Nat.sub (Nat.shiftLeft 1 w) 1

def mAnd (w o : Nat) (pre : MSet) : List MRow → Nat
  | [] => Nat.land (mFull w) (Nat.xor (mFull w) (mOr w o pre))
  | (_, fac, bad) :: t =>
    Nat.land (mAnd w o pre t) (Nat.lor (Nat.xor (mFull w) (mOr w o fac)) (mOr w o bad))

def mBlock (pre : MSet) (rs : List MRow) (l j : Nat) : Bool :=
  let w := Nat.shiftLeft 1 l
  let o := Nat.mul w j
  mRest o l (mAnd w o pre rs)

end Brennan

end

/-! ## Progressions for large prime squares -/

section

namespace Brennan

noncomputable def highAll (f : Nat → Bool) : Nat → Bool :=
  Nat.rec true (fun n ih => bif f n then ih else false)

/-- A candidate for the odd residue r modulo 2s satisfying s ∣ k*r+1.
Here s=q². For 1 ≤ k ≤ 31 the four-bit entries store an exponent e
such that s^e is normally an inverse of s modulo 2k. The checker
verifies both conditions on each residue independently. -/
def highResidue (s k : Nat) : Nat :=
  let d := k.add k
  let e := Nat.land (Nat.shiftRight 0xe1d28591a42182731250412120100000 (k.mul 4)) 15
  let j := (((Nat.pow (s.mod d) e).mul k.succ).pred.mod d).succ
  (((s.mul j).pred).div k).mod (s.add s)

def highFact : Nat := 0xd0f31cd4d451ec9077cce6688702ff9e09c461c044961454472645028cb1302ad1b0d1044e9b15c355dd2071e2b7ff35f46ea3ff95adafaef5b5ec4c5e28b48079b0cf5b96b21ee209283147659adeae441375203d3417d23fa72c96ae6766edea06aa5188bf7c8c7a222f7996976792210d388dc2cb80449a1f9a9da90115ba65a77daa35dac8d00000000000000000000000000000000000000000000000000

def highSkip (test : Nat → Bool) (p : Nat) : Bool :=
  bif Nat.beq (p.gcd highFact) 1 then test p else true

noncomputable def highRow (test : Nat → Bool) (s k : Nat) : Bool :=
  let step := s.add s
  let r := highResidue s k
  let a := bif Nat.ble r 65536 then r.add step else r
  Nat.beq (r.mod 2) 1 && Nat.beq ((k.mul r).succ.mod s) 0 &&
    highAll (fun t => highSkip test (a.add (step.mul t))) (((1212153855:Nat).add step).sub a |>.div step)

noncomputable def highCheck (test : Nat → Bool) (ks : List Nat) (lo hi : Nat) : Bool :=
  highAll (fun i =>
    let q := lo.add i
    bif Nat.beq (q.gcd highFact) 1 then ks.all (highRow test (q.mul q)) else true) (hi.sub lo)

end Brennan

end

/-! ## Coverage of each large-square progression -/

section

namespace Brennan

theorem highAll_iff {f : Nat → Bool} {n : Nat} :
    highAll f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi
      omega
    · intro _
      rfl
  | succ n ih =>
    have hs : highAll f (n+1) = (f n && highAll f n) := by
      change (bif f n then highAll f n else false) = (f n && highAll f n)
      cases f n <;> rfl
    rw [hs, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn,hl⟩ i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
      · exact hn
      · exact hl i h
    · intro h
      exact ⟨h n (Nat.lt_succ_self _), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

theorem highCheck_iff {test : Nat → Bool} {ks : List Nat} {lo hi : Nat} :
    highCheck test ks lo hi = true ↔
      ∀ q, lo ≤ q → q < hi → q.gcd highFact = 1 →
        ∀ k ∈ ks, highRow test (q*q) k = true := by
  rw [highCheck, highAll_iff, show hi.sub lo = hi-lo from rfl]
  constructor
  · intro h q hl hh hg
    have ha := h (q-lo) (by omega)
    change (bif Nat.beq ((lo+(q-lo)).gcd highFact) 1 then
      ks.all (highRow test ((lo+(q-lo))*(lo+(q-lo)))) else true) = true at ha
    rw [Nat.add_sub_of_le hl, hg] at ha
    exact List.all_eq_true.mp ha
  · intro h i hi'
    change (bif Nat.beq ((lo+i).gcd highFact) 1 then
      ks.all (highRow test ((lo+i)*(lo+i))) else true) = true
    cases hg : Nat.beq ((lo+i).gcd highFact) 1 with
    | false => rfl
    | true => exact List.all_eq_true.mpr (h (lo+i) (by omega) (by omega) (Nat.beq_eq.mp hg))

theorem highCheck_join {test : Nat → Bool} {ks : List Nat} {a b c : Nat}
    (hl : highCheck test ks a b = true) (hr : highCheck test ks b c = true) :
    highCheck test ks a c = true := by
  refine highCheck_iff.mpr (fun q hq hq' => ?_)
  rcases Nat.lt_or_ge q b with h|h
  · exact highCheck_iff.mp hl q hq h
  · exact highCheck_iff.mp hr q h hq'

theorem highCheck_append {test : Nat → Bool} {ks ls : List Nat} {a b : Nat}
    (hl : highCheck test ks a b = true) (hr : highCheck test ls a b = true) :
    highCheck test (ks ++ ls) a b = true := by
  refine highCheck_iff.mpr (fun q hq hq' hg k hk => ?_)
  rcases List.mem_append.mp hk with h|h
  · exact highCheck_iff.mp hl q hq hq' hg k h
  · exact highCheck_iff.mp hr q hq hq' hg k h

theorem highCheck_cons {test : Nat → Bool} {k a b : Nat} {ks : List Nat}
    (hl : highCheck test [k] a b = true) (hr : highCheck test ks a b = true) :
    highCheck test (k :: ks) a b = true :=
  highCheck_append hl hr

theorem highGcd {p : Nat} (hp : p.Prime) (h : 205 < p) : p.gcd highFact = 1 := by
  have hfact : highFact = Nat.factorial 205 := by decide +kernel
  rw [hfact]
  exact hp.coprime_factorial_of_lt h

theorem highIndex {test : Nat → Bool} {p r step : Nat}
    (hp : p.Prime) (hp₀ : 65536 < p) (hp₁ : p < 1212153856)
    (hs : 0 < step) (he : p % step = r)
    (hc : let a := bif Nat.ble r 65536 then r + step else r
          highAll (fun t => highSkip test (a + step*t)) ((1212153855+step-a)/step) = true) :
    test p = true := by
  let a := bif Nat.ble r 65536 then r + step else r
  have ha : r + step * (p/step) = p := by rw [← he, Nat.mod_add_div]
  have hi : ∃ t, a + step*t = p := by
    unfold a
    cases hb : Nat.ble r 65536 with
    | false => exact ⟨p/step,ha⟩
    | true =>
      have hr := Nat.ble_eq.mp hb
      cases ht : p/step with
      | zero =>
        rw [ht,Nat.mul_zero] at ha
        omega
      | succ t =>
        rw [ht,Nat.mul_succ] at ha
        refine ⟨t,?_⟩
        change r + step + step*t = p
        omega
  obtain ⟨t, ht⟩ := hi
  have hlt : t < (1212153855+step-a)/step := by
    apply (Nat.le_div_iff_mul_le hs).mpr
    rw [Nat.succ_mul, Nat.mul_comm t step]
    omega
  have htest : highSkip test (a + step*t) = true := highAll_iff.mp hc t hlt
  rw [ht, highSkip, highGcd hp (by omega)] at htest
  exact htest

theorem highCheck_spec {test : Nat → Bool} {ks : List Nat} {lo hi p q k : Nat}
    (hc : highCheck test ks lo hi = true) (hlo : 205 < lo)
    (hl : lo ≤ q) (hh : q < hi) (hq : q.Prime) (hk : k ∈ ks) (_hk₀ : 0 < k)
    (hp : p.Prime) (hp₀ : 65536 < p) (hp₁ : p < 1212153856) (hd : q^2 ∣ k*p+1) :
    test p = true := by
  have hrow := highCheck_iff.mp hc q hl hh (highGcd hq (by omega)) k hk
  rw [← sq] at hrow
  let s := q^2
  let r := highResidue s k
  let step := s+s
  have hs : 0 < step := Nat.add_pos_left (Nat.pow_pos hq.pos) _
  have hr : r < step := Nat.mod_lt _ hs
  change (Nat.beq (r%2) 1 && Nat.beq ((k*r+1)%s) 0 &&
    highAll (fun t => highSkip test ((bif Nat.ble r 65536 then r+step else r) + step*t))
      ((1212153855+step-(bif Nat.ble r 65536 then r+step else r))/step)) = true at hrow
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hrow
  have hqk : s.Coprime k := by
    refine Nat.Coprime.pow_left 2 (hq.coprime_iff_not_dvd.mpr (fun h => ?_))
    have hqd : q ∣ k*p+1 := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd h p)).mpr hqd)
  have he : p ≡ r [MOD s] := by
    apply Nat.ModEq.cancel_left_of_coprime hqk
    apply Nat.ModEq.add_right_cancel' 1
    have hv : s ∣ k*r+1 := Nat.dvd_iff_mod_eq_zero.mpr hrow.1.2
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hv).symm
  have he₂ : p ≡ r [MOD 2] := (hp.mod_two_eq_one_iff_ne_two.mpr (by omega)).trans hrow.1.1.symm
  have hcs : Nat.Coprime 2 s :=
    (Nat.coprime_two_left.mpr (hq.odd_of_ne_two (by omega))).pow_right 2
  have hf : p % step = r % step := by
    change p ≡ r [MOD s+s]
    rw [← two_mul]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcs).mp ⟨he₂,he⟩
  rw [Nat.mod_eq_of_lt hr] at hf
  exact highIndex hp hp₀ hp₁ hs hf hrow.2

end Brennan

end

/-! ## Validating the progression parameters -/

section

namespace Brennan

/- Bit i of a block starting at o represents p = 2(o+i)+1.  Membership in
a progression is used in two directions.  A divisor hit must imply that it
divides k*p+1.  For a square we have to detect every actual hit. -/

def mPreOK (a : Nat × Nat) : Bool :=
  decide (1 < a.1) && decide (a.1 ≤ 65536) && Nat.beq ((2*a.2) % a.1) (1 % a.1)

def mFactorOK (k : Nat) (a : Nat × Nat) : Bool :=
  let d := a.1*(1+k%2)
  decide (k < d) && decide (d ≤ 400) && Nat.beq (2*k*a.1 % d) 0 &&
    Nat.beq ((2*k*a.2) % d) ((k+1) % d)

def mSqOK (k q : Nat) (a : Nat × Nat) : Bool :=
  let c := bif Nat.beq q 2 then 2 else 1
  let e := bif Nat.beq q 2 then k else 2*k
  Nat.beq (c*a.1) (q*q) && Nat.beq (a.1.gcd e) 1 &&
    Nat.beq ((2*k*a.2) % (q*q)) ((k+1) % (q*q))

def mRowOK (qs ks : List Nat) (r : MRow) : Bool :=
  let k := r.1
  decide (0 < k) && ks.contains k && r.2.1.all (mFactorOK k) &&
    qs.all (fun q => Nat.beq (k % q) 0 || r.2.2.any (mSqOK k q))

theorem mOr_of_dvd {w o m h i : Nat} {s : MSet} (hi : i < w)
    (ha : (m,h) ∈ s) (hm : 0 < m) (hd : m ∣ o+i+h) :
    (mOr w o s).testBit i = true := by
  induction s with
  | nil => simp at ha
  | cons a t ih =>
    obtain ⟨u,v⟩ := a
    rw [mOr, Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp ha with he|ht
    · cases he
      left
      rw [hit_spec hm hi]
      change m ∣ i + (o+h)
      rwa [show i + (o+h) = o+i+h by omega]
    · exact Or.inr (ih ht)

theorem mOr_exists {w o i : Nat} {s : MSet} (hi : i < w)
    (hm : ∀ a ∈ s, 0 < a.1) (hs : (mOr w o s).testBit i = true) :
    ∃ m h : ℕ, (m,h) ∈ s ∧ m ∣ o+i+h := by
  induction s with
  | nil => simp [mOr] at hs
  | cons a t ih =>
    obtain ⟨m,h⟩ := a
    rw [mOr, Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true] at hs
    rcases hs with hh|ht
    · refine ⟨m,h,List.mem_cons_self,?_⟩
      rw [hit_spec (hm (m,h) List.mem_cons_self) hi] at hh
      rwa [show o+i+h = i+(o+h) by omega]
    · obtain ⟨x,y,hx,hy⟩ := ih (fun a ha => hm a (List.mem_cons_of_mem _ ha)) ht
      exact ⟨x,y,List.mem_cons_of_mem _ hx,hy⟩

theorem mPre_spec {w o i : Nat} {s : MSet} (hi : i < w)
    (hp : Nat.Prime (2*(o+i)+1)) (hlo : 65536 < 2*(o+i)+1)
    (hc : s.all mPreOK = true) : (mOr w o s).testBit i = false := by
  simp only [List.all_eq_true, mPreOK, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hc
  apply (Bool.not_eq_true _).mp
  intro h
  obtain ⟨m,t,hm,hd⟩ := mOr_exists hi (fun a ha =>
    Nat.lt_trans (by decide : 0 < 1) (hc a ha).1.1) h
  obtain ⟨⟨hl,hu⟩,he⟩ := hc (m,t) hm
  change 1 < m at hl
  change m ≤ 65536 at hu
  have he' : 2*t ≡ 1 [MOD m] := he
  have hv : m ∣ 2*(o+i)+1 :=
    ((he'.add_left (2*(o+i))).dvd_iff (dvd_refl m)).mp (by
      rw [← Nat.mul_add]
      exact dvd_mul_of_dvd_right hd 2)
  rcases hp.eq_one_or_self_of_dvd _ hv with h|h <;> omega

theorem mFactor_spec {w o i k : Nat} {s : MSet} (hi : i < w)
    (hc : s.all (mFactorOK k) = true) (hs : (mOr w o s).testBit i = true) :
    ∃ d : ℕ, k < d ∧ d ≤ 400 ∧ d ∣ k*(2*(o+i)+1)+1 := by
  simp only [List.all_eq_true, mFactorOK, Bool.and_eq_true, decide_eq_true_eq,
    Nat.beq_eq] at hc
  obtain ⟨m,h,hm,hd⟩ := mOr_exists hi (fun a ha => by
    have := (hc a ha).1.1.1
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at this
    omega) hs
  obtain ⟨⟨⟨hl,hu⟩,hv⟩,he⟩ := hc (m,h) hm
  let d := m*(1+k%2)
  refine ⟨d,hl,hu,?_⟩
  have he' : 2*k*h ≡ k+1 [MOD d] := he
  have hv' : d ∣ 2*k*m := Nat.dvd_iff_mod_eq_zero.mpr hv
  rw [show k*(2*(o+i)+1)+1 = 2*k*(o+i)+(k+1) by ring]
  apply ((he'.add_left _).dvd_iff (dvd_refl _)).mp
  rw [← Nat.mul_add]
  exact dvd_trans hv' (Nat.mul_dvd_mul_left _ hd)

theorem mSq_spec {w o i k q : Nat} {s : MSet} (hi : i < w) (hq : q.Prime)
    (hc : (Nat.beq (k % q) 0 || s.any (mSqOK k q)) = true)
    (hd : q^2 ∣ k*(2*(o+i)+1)+1) : (mOr w o s).testBit i = true := by
  rw [Bool.or_eq_true] at hc
  rcases hc with hk|hs
  · have hk' : q ∣ k := Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp hk)
    have hq' := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hd
    exact (hq.not_dvd_one ((Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd hk' _)).mpr hq')).elim
  obtain ⟨⟨m,h⟩,ha,he⟩ := List.any_eq_true.mp hs
  let c := bif Nat.beq q 2 then 2 else 1
  let e := bif Nat.beq q 2 then k else 2*k
  have hce : c*e = 2*k ∧ 0 < c := by
    unfold c e
    cases Nat.beq q 2 <;> simp
  simp only [mSqOK, Bool.and_eq_true, Nat.beq_eq] at he
  have hm : c*m = q*q := he.1.1
  have hg : m.Coprime e := he.1.2
  have he' : 2*k*h ≡ k+1 [MOD q*q] := he.2
  rw [sq,show k*(2*(o+i)+1)+1 = 2*k*(o+i)+(k+1) by ring] at hd
  have hv := ((he'.add_left (2*k*(o+i))).dvd_iff (dvd_refl _)).mpr hd
  rw [← Nat.mul_add, ← hm, ← hce.1, Nat.mul_assoc c] at hv
  refine mOr_of_dvd hi ha ?_ (hg.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hce.2 hv))
  by_contra! hz
  have := Nat.mul_pos hq.pos hq.pos
  rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hm
  omega

end Brennan

end

/-! ## Soundness of an entire block -/

section

namespace Brennan

/-- At an index removed in row k, a certified divisor gives a splitting.
A repeated small prime would have suppressed removal. The remaining
prime squares are all covered by the separate progression checks. -/
theorem mRow_spec {w o i Q k : Nat} {qs ks : List Nat} {fac bad : MSet}
    (hi : i < w) (hp : Nat.Prime (2*(o+i)+1)) (hlo : 65536 < 2*(o+i)+1)
    (hu : 2*(o+i)+1 < 1212153856) (hq : 205 < Q)
    (hqs : ∀ q : Nat, q.Prime → q < Q → q ∈ qs)
    (hh : highCheck apTest ks Q 65536 = true)
    (hr : mRowOK qs ks (k,fac,bad) = true)
    (hf : (mOr w o fac).testBit i = true)
    (hb : (mOr w o bad).testBit i = false) : aptGoal (2*(o+i)+1) := by
  simp only [mRowOK, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hr
  obtain ⟨⟨⟨hk,hks⟩,hf'⟩,hb'⟩ := hr
  obtain ⟨d,hkd,hdu,hd⟩ := mFactor_spec hi hf' hf
  refine mFinish hp hlo (by omega) hk hkd hdu hd ?_
  intro q hpq hq' hdq
  rcases lt_or_ge q Q with hs|hs
  · have hbad := mSq_spec hi hpq (List.all_eq_true.mp hb' q (hqs q hpq hs)) hdq
    rw [hb] at hbad
    contradiction
  · exact highCheck_spec hh hq hs hq' hpq hks hk hp hlo hu hdq

theorem mFull_spec {w i : Nat} (hi : i < w) : (mFull w).testBit i = true := by
  change ((1 <<< w : Nat) - 1).testBit i = true
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true hi]

theorem mAnd_spec {w o i Q : Nat} {qs ks : List Nat} {pre : MSet} {rs : List MRow}
    (hi : i < w) (hp : Nat.Prime (2*(o+i)+1)) (hlo : 65536 < 2*(o+i)+1)
    (hu : 2*(o+i)+1 < 1212153856) (hq : 205 < Q)
    (hqs : ∀ q : Nat, q.Prime → q < Q → q ∈ qs)
    (hh : highCheck apTest ks Q 65536 = true)
    (hc : pre.all mPreOK = true) (hr : rs.all (mRowOK qs ks) = true)
    (hn : ¬ aptGoal (2*(o+i)+1)) : (mAnd w o pre rs).testBit i = true := by
  induction rs with
  | nil =>
    rw [mAnd, Nat.land_eq, Nat.xor_eq, Nat.testBit_and, Nat.testBit_xor, mFull_spec hi,
      mPre_spec hi hp hlo hc]
    rfl
  | cons r t ih =>
    obtain ⟨k,fac,bad⟩ := r
    rw [List.all_cons, Bool.and_eq_true] at hr
    rw [mAnd, Nat.land_eq, Nat.lor_eq, Nat.xor_eq, Nat.testBit_and, Nat.testBit_or,
      Nat.testBit_xor, mFull_spec hi, ih hr.2]
    cases hf : (mOr w o fac).testBit i with
    | false => rfl
    | true =>
      cases hb : (mOr w o bad).testBit i with
      | true => rfl
      | false => exact (hn (mRow_spec hi hp hlo hu hq hqs hh hr.1 hf hb)).elim

def mRange (pre : MSet) (rs : List MRow) (l a b : Nat) : Prop :=
  ∀ j, a ≤ j → j < b → mBlock pre rs l j = true

theorem mSingle {pre : MSet} {rs : List MRow} {l a : Nat} (ha : mBlock pre rs l a = true) :
    mRange pre rs l a (a+1) := by
  intro j hj hj'
  rwa [show j = a by omega]

theorem mJoin {pre : MSet} {rs : List MRow} {l a b c : Nat}
    (ha : mRange pre rs l a b) (hb : mRange pre rs l b c) : mRange pre rs l a c := by
  intro j hj hj'
  rcases lt_or_ge j b with h|h
  · exact ha j hj h
  · exact hb j h hj'

theorem mComplete {pre : MSet} {rs : List MRow} {l b Q : Nat} {qs ks : List Nat}
    (hq : 205 < Q) (hqs : ∀ q : Nat, q.Prime → q < Q → q ∈ qs)
    (hh : highCheck apTest ks Q 65536 = true)
    (hc : pre.all mPreOK = true) (hr : rs.all (mRowOK qs ks) = true)
    (hs : mRange pre rs l 0 b) (hw : 606076928 ≤ b * 2^l)
    {p : ℕ} (hp : p.Prime) (hlo : 65536 < p) (hu : p < 1212153856) : aptGoal p := by
  obtain ⟨n,rfl⟩ := hp.odd_of_ne_two (by omega)
  let w := 2^l
  let j := n/w
  let i := n%w
  have hw' : 0 < w := Nat.two_pow_pos _
  have hj : j < b := (Nat.div_lt_iff_lt_mul hw').mpr (by unfold w; omega)
  have hi : i < w := Nat.mod_lt n hw'
  have he : w*j+i = n := Nat.div_add_mod n w
  rw [← he] at hp hlo hu ⊢
  by_contra hn
  have hz := mAnd_spec hi hp hlo hu hq hqs hh hc hr hn
  have hm := hs j (Nat.zero_le j) hj
  simp only [mBlock,Nat.shiftLeft_eq',Nat.one_shiftLeft] at hm
  exact hn (apTest_spec hp hlo (by omega) (mRest_spec hm hi hz hlo))

end Brennan

end

/-! ## Progression tables -/

section

namespace Brennan
def mPre : MSet := [(3, 2), (5, 3), (7, 4), (11, 6), (13, 7), (17, 9), (19, 10), (23, 12), (29, 15), (31, 16), (37, 19), (41, 21), (43, 22), (47, 24), (53, 27), (59, 30), (61, 31), (67, 34), (71, 36), (73, 37), (79, 40), (83, 42), (89, 45)]
set_option maxRecDepth 4096 in
def mr1 : MRow := (1, [(1, 0)], [(2, 1), (9, 1), (25, 1), (49, 1), (121, 1), (169, 1), (289, 1), (361, 1), (529, 1), (841, 1), (961, 1), (1369, 1), (1681, 1), (1849, 1), (2209, 1), (2809, 1), (3481, 1), (3721, 1), (4489, 1), (5041, 1), (5329, 1), (6241, 1), (6889, 1), (7921, 1), (9409, 1), (10201, 1), (10609, 1), (11449, 1), (11881, 1), (12769, 1), (16129, 1), (17161, 1), (18769, 1), (19321, 1), (22201, 1), (22801, 1), (24649, 1), (26569, 1), (27889, 1), (29929, 1), (32041, 1), (32761, 1), (36481, 1), (37249, 1), (38809, 1), (39601, 1), (44521, 1), (49729, 1), (51529, 1), (52441, 1), (54289, 1), (57121, 1), (58081, 1), (63001, 1), (66049, 1), (69169, 1), (72361, 1), (73441, 1), (76729, 1), (78961, 1), (80089, 1), (85849, 1), (94249, 1), (96721, 1), (97969, 1), (100489, 1), (109561, 1), (113569, 1), (120409, 1), (121801, 1), (124609, 1), (128881, 1), (134689, 1), (139129, 1), (143641, 1), (146689, 1), (151321, 1), (157609, 1), (160801, 1), (167281, 1), (175561, 1), (177241, 1), (185761, 1), (187489, 1), (192721, 1), (196249, 1), (201601, 1), (208849, 1), (212521, 1), (214369, 1), (218089, 1), (229441, 1), (237169, 1), (241081, 1), (249001, 1)])
set_option maxRecDepth 4096 in
def mr2 : MRow := (2, [(3, 0), (5, 2), (7, 6), (11, 9), (13, 4), (17, 5), (19, 15), (23, 18), (29, 8), (31, 24), (37, 10), (41, 11), (43, 33), (47, 36), (53, 14), (59, 45), (61, 16), (67, 51), (71, 54), (73, 19), (79, 60), (83, 63), (89, 23), (97, 25), (101, 26), (103, 78), (107, 81), (109, 28), (113, 29), (127, 96)], [(9, 3), (25, 7), (49, 13), (121, 31), (169, 43), (289, 73), (361, 91), (529, 133), (841, 211), (961, 241), (1369, 343), (1681, 421), (1849, 463), (2209, 553), (2809, 703), (3481, 871), (3721, 931), (4489, 1123), (5041, 1261), (5329, 1333), (6241, 1561), (6889, 1723), (7921, 1981), (9409, 2353), (10201, 2551), (10609, 2653), (11449, 2863), (11881, 2971), (12769, 3193), (16129, 4033), (17161, 4291), (18769, 4693), (19321, 4831), (22201, 5551), (22801, 5701), (24649, 6163), (26569, 6643), (27889, 6973), (29929, 7483), (32041, 8011), (32761, 8191), (36481, 9121), (37249, 9313), (38809, 9703), (39601, 9901), (44521, 11131), (49729, 12433), (51529, 12883), (52441, 13111), (54289, 13573), (57121, 14281), (58081, 14521), (63001, 15751), (66049, 16513), (69169, 17293), (72361, 18091), (73441, 18361), (76729, 19183), (78961, 19741), (80089, 20023), (85849, 21463), (94249, 23563), (96721, 24181), (97969, 24493), (100489, 25123), (109561, 27391), (113569, 28393), (120409, 30103), (121801, 30451), (124609, 31153), (128881, 32221), (134689, 33673), (139129, 34783), (143641, 35911), (146689, 36673), (151321, 37831), (157609, 39403), (160801, 40201), (167281, 41821), (175561, 43891), (177241, 44311), (185761, 46441), (187489, 46873), (192721, 48181), (196249, 49063), (201601, 50401), (208849, 52213), (212521, 53131), (214369, 53593), (218089, 54523), (229441, 57361), (237169, 59293), (241081, 60271), (249001, 62251)])
set_option maxRecDepth 4096 in
def mr3 : MRow := (3, [(5, 4), (7, 3), (11, 8), (13, 5), (17, 12), (19, 7), (23, 16), (29, 20), (31, 11), (37, 13), (41, 28), (43, 15), (47, 32), (53, 36), (59, 40), (61, 21), (67, 23), (71, 48), (73, 25), (79, 27), (83, 56), (89, 60), (97, 33), (101, 68), (103, 35), (107, 72), (109, 37), (113, 76), (127, 43)], [(2, 0), (25, 9), (49, 17), (121, 41), (169, 57), (289, 97), (361, 121), (529, 177), (841, 281), (961, 321), (1369, 457), (1681, 561), (1849, 617), (2209, 737), (2809, 937), (3481, 1161), (3721, 1241), (4489, 1497), (5041, 1681), (5329, 1777), (6241, 2081), (6889, 2297), (7921, 2641), (9409, 3137), (10201, 3401), (10609, 3537), (11449, 3817), (11881, 3961), (12769, 4257), (16129, 5377), (17161, 5721), (18769, 6257), (19321, 6441), (22201, 7401), (22801, 7601), (24649, 8217), (26569, 8857), (27889, 9297), (29929, 9977), (32041, 10681), (32761, 10921), (36481, 12161), (37249, 12417), (38809, 12937), (39601, 13201), (44521, 14841), (49729, 16577), (51529, 17177), (52441, 17481), (54289, 18097), (57121, 19041), (58081, 19361), (63001, 21001), (66049, 22017), (69169, 23057), (72361, 24121), (73441, 24481), (76729, 25577), (78961, 26321), (80089, 26697), (85849, 28617), (94249, 31417), (96721, 32241), (97969, 32657), (100489, 33497), (109561, 36521), (113569, 37857), (120409, 40137), (121801, 40601), (124609, 41537), (128881, 42961), (134689, 44897), (139129, 46377), (143641, 47881), (146689, 48897), (151321, 50441), (157609, 52537), (160801, 53601), (167281, 55761), (175561, 58521), (177241, 59081), (185761, 61921), (187489, 62497), (192721, 64241), (196249, 65417), (201601, 67201), (208849, 69617), (212521, 70841), (214369, 71457), (218089, 72697), (229441, 76481), (237169, 79057), (241081, 80361), (249001, 83001)])
set_option maxRecDepth 4096 in
def mr4 : MRow := (4, [(5, 0), (7, 5), (11, 2), (13, 12), (17, 7), (19, 3), (23, 15), (29, 26), (31, 20), (37, 33), (41, 16), (43, 6), (47, 30), (53, 47), (59, 8), (61, 54), (67, 9), (71, 45), (73, 28), (79, 50), (83, 11), (89, 34), (97, 37), (101, 89), (103, 65), (107, 14), (109, 96), (113, 43), (127, 80)], [(9, 4), (25, 10), (49, 19), (121, 46), (169, 64), (289, 109), (361, 136), (529, 199), (841, 316), (961, 361), (1369, 514), (1681, 631), (1849, 694), (2209, 829), (2809, 1054), (3481, 1306), (3721, 1396), (4489, 1684), (5041, 1891), (5329, 1999), (6241, 2341), (6889, 2584), (7921, 2971), (9409, 3529), (10201, 3826), (10609, 3979), (11449, 4294), (11881, 4456), (12769, 4789), (16129, 6049), (17161, 6436), (18769, 7039), (19321, 7246), (22201, 8326), (22801, 8551), (24649, 9244), (26569, 9964), (27889, 10459), (29929, 11224), (32041, 12016), (32761, 12286), (36481, 13681), (37249, 13969), (38809, 14554), (39601, 14851), (44521, 16696), (49729, 18649), (51529, 19324), (52441, 19666), (54289, 20359), (57121, 21421), (58081, 21781), (63001, 23626), (66049, 24769), (69169, 25939), (72361, 27136), (73441, 27541), (76729, 28774), (78961, 29611), (80089, 30034), (85849, 32194), (94249, 35344), (96721, 36271), (97969, 36739), (100489, 37684), (109561, 41086), (113569, 42589), (120409, 45154), (121801, 45676), (124609, 46729), (128881, 48331), (134689, 50509), (139129, 52174), (143641, 53866), (146689, 55009), (151321, 56746), (157609, 59104), (160801, 60301), (167281, 62731), (175561, 65836), (177241, 66466), (185761, 69661), (187489, 70309), (192721, 72271), (196249, 73594), (201601, 75601), (208849, 78319), (212521, 79696), (214369, 80389), (218089, 81784), (229441, 86041), (237169, 88939), (241081, 90406), (249001, 93376)])
set_option maxRecDepth 4096 in
def mr6 : MRow := (6, [(7, 0), (11, 7), (13, 6), (17, 2), (19, 18), (23, 14), (29, 3), (31, 29), (37, 16), (41, 4), (43, 40), (47, 28), (53, 5), (59, 35), (61, 26), (67, 62), (71, 42), (73, 31), (79, 73), (83, 49), (89, 8), (97, 41), (101, 9), (103, 95), (107, 63), (109, 46), (113, 10), (127, 117)], [(25, 11), (49, 21), (121, 51), (169, 71), (289, 121), (361, 151), (529, 221), (841, 351), (961, 401), (1369, 571), (1681, 701), (1849, 771), (2209, 921), (2809, 1171), (3481, 1451), (3721, 1551), (4489, 1871), (5041, 2101), (5329, 2221), (6241, 2601), (6889, 2871), (7921, 3301), (9409, 3921), (10201, 4251), (10609, 4421), (11449, 4771), (11881, 4951), (12769, 5321), (16129, 6721), (17161, 7151), (18769, 7821), (19321, 8051), (22201, 9251), (22801, 9501), (24649, 10271), (26569, 11071), (27889, 11621), (29929, 12471), (32041, 13351), (32761, 13651), (36481, 15201), (37249, 15521), (38809, 16171), (39601, 16501), (44521, 18551), (49729, 20721), (51529, 21471), (52441, 21851), (54289, 22621), (57121, 23801), (58081, 24201), (63001, 26251), (66049, 27521), (69169, 28821), (72361, 30151), (73441, 30601), (76729, 31971), (78961, 32901), (80089, 33371), (85849, 35771), (94249, 39271), (96721, 40301), (97969, 40821), (100489, 41871), (109561, 45651), (113569, 47321), (120409, 50171), (121801, 50751), (124609, 51921), (128881, 53701), (134689, 56121), (139129, 57971), (143641, 59851), (146689, 61121), (151321, 63051), (157609, 65671), (160801, 67001), (167281, 69701), (175561, 73151), (177241, 73851), (185761, 77401), (187489, 78121), (192721, 80301), (196249, 81771), (201601, 84001), (208849, 87021), (212521, 88551), (214369, 89321), (218089, 90871), (229441, 95601), (237169, 98821), (241081, 100451), (249001, 103751)])
set_option maxRecDepth 4096 in
def mr7 : MRow := (7, [(5, 2), (11, 10), (13, 8), (17, 3), (19, 6), (23, 17), (29, 13), (31, 5), (37, 27), (41, 24), (43, 19), (47, 14), (53, 46), (59, 9), (61, 18), (67, 58), (71, 31), (73, 11), (79, 57), (83, 48), (89, 26), (97, 56), (101, 15), (103, 30), (107, 77), (109, 94), (113, 49), (127, 55)], [(2, 0), (9, 7), (25, 22), (121, 87), (169, 73), (289, 207), (361, 310), (529, 454), (841, 361), (961, 687), (1369, 1174), (1681, 721), (1849, 793), (2209, 1894), (2809, 2007), (3481, 2487), (3721, 3190), (4489, 3207), (5041, 2161), (5329, 3807), (6241, 5350), (6889, 2953), (7921, 6790), (9409, 4033), (10201, 7287), (10609, 9094), (11449, 9814), (11881, 8487), (12769, 5473), (16129, 6913), (17161, 14710), (18769, 13407), (19321, 8281), (22201, 19030), (22801, 16287), (24649, 17607), (26569, 22774), (27889, 11953), (29929, 25654), (32041, 22887), (32761, 14041), (36481, 31270), (37249, 26607), (38809, 16633), (39601, 28287), (44521, 19081), (49729, 21313), (51529, 36807), (52441, 44950), (54289, 46534), (57121, 24481), (58081, 41487), (63001, 27001), (66049, 56614), (69169, 49407), (72361, 51687), (73441, 62950), (76729, 54807), (78961, 33841), (80089, 57207), (85849, 36793), (94249, 40393), (96721, 69087), (97969, 83974), (100489, 86134), (109561, 93910), (113569, 48673), (120409, 86007), (121801, 52201), (124609, 89007), (128881, 110470), (134689, 96207), (139129, 119254), (143641, 61561), (146689, 125734), (151321, 108087), (157609, 135094), (160801, 137830), (167281, 119487), (175561, 75241), (177241, 75961), (185761, 132687), (187489, 80353), (192721, 165190), (196249, 168214), (201601, 86401), (208849, 179014), (212521, 91081), (214369, 91873), (218089, 186934), (229441, 163887), (237169, 169407), (241081, 103321), (249001, 213430)])
set_option maxRecDepth 4096 in
def mr8 : MRow := (8, [(11, 4), (13, 3), (15, 9), (17, 8), (19, 16), (21, 15), (23, 2), (29, 6), (31, 18), (35, 29), (37, 26), (41, 39), (43, 14), (47, 27), (53, 37), (59, 19), (61, 12), (67, 55), (71, 5), (73, 69), (79, 45), (83, 68), (89, 84), (97, 43), (101, 70), (103, 7), (107, 34), (109, 21), (113, 50), (127, 72)], [(9, 0), (25, 24), (49, 22), (121, 114), (169, 159), (289, 127), (361, 339), (529, 232), (841, 789), (961, 421), (1369, 1284), (1681, 736), (1849, 1734), (2209, 967), (2809, 2634), (3481, 3264), (3721, 3489), (4489, 4209), (5041, 2206), (5329, 2332), (6241, 2731), (6889, 6459), (7921, 3466), (9409, 4117), (10201, 9564), (10609, 4642), (11449, 10734), (11881, 11139), (12769, 5587), (16129, 7057), (17161, 16089), (18769, 8212), (19321, 18114), (22201, 20814), (22801, 9976), (24649, 23109), (26569, 24909), (27889, 12202), (29929, 28059), (32041, 30039), (32761, 30714), (36481, 15961), (37249, 16297), (38809, 36384), (39601, 17326), (44521, 41739), (49729, 21757), (51529, 48309), (52441, 49164), (54289, 23752), (57121, 24991), (58081, 25411), (63001, 59064), (66049, 28897), (69169, 30262), (72361, 67839), (73441, 32131), (76729, 71934), (78961, 34546), (80089, 75084), (85849, 80484), (94249, 88359), (96721, 42316), (97969, 42862), (100489, 94209), (109561, 102714), (113569, 49687), (120409, 112884), (121801, 114189), (124609, 54517), (128881, 56386), (134689, 58927), (139129, 130434), (143641, 134664), (146689, 64177), (151321, 141864), (157609, 147759), (160801, 70351), (167281, 73186), (175561, 164589), (177241, 166164), (185761, 81271), (187489, 82027), (192721, 84316), (196249, 183984), (201601, 88201), (208849, 91372), (212521, 199239), (214369, 93787), (218089, 204459), (229441, 100381), (237169, 103762), (241081, 226014), (249001, 233439)])
set_option maxRecDepth 4096 in
def mr10 : MRow := (10, [(11, 0), (13, 9), (17, 15), (19, 11), (21, 10), (23, 4), (29, 2), (31, 30), (37, 32), (41, 19), (43, 7), (47, 17), (53, 35), (59, 33), (61, 28), (67, 24), (71, 68), (73, 48), (79, 44), (83, 13), (89, 5), (97, 83), (101, 46), (103, 16), (107, 38), (109, 6), (113, 74), (127, 45)], [(9, 1), (49, 3), (121, 55), (169, 9), (289, 15), (361, 163), (529, 27), (841, 379), (961, 433), (1369, 69), (1681, 757), (1849, 93), (2209, 111), (2809, 141), (3481, 1567), (3721, 1675), (4489, 225), (5041, 2269), (5329, 267), (6241, 2809), (6889, 345), (7921, 3565), (9409, 471), (10201, 4591), (10609, 531), (11449, 573), (11881, 5347), (12769, 639), (16129, 807), (17161, 7723), (18769, 939), (19321, 8695), (22201, 9991), (22801, 10261), (24649, 1233), (26569, 1329), (27889, 1395), (29929, 1497), (32041, 14419), (32761, 14743), (36481, 16417), (37249, 1863), (38809, 1941), (39601, 17821), (44521, 20035), (49729, 2487), (51529, 2577), (52441, 23599), (54289, 2715), (57121, 25705), (58081, 26137), (63001, 28351), (66049, 3303), (69169, 3459), (72361, 32563), (73441, 33049), (76729, 3837), (78961, 35533), (80089, 4005), (85849, 4293), (94249, 4713), (96721, 43525), (97969, 4899), (100489, 5025), (109561, 49303), (113569, 5679), (120409, 6021), (121801, 54811), (124609, 6231), (128881, 57997), (134689, 6735), (139129, 6957), (143641, 64639), (146689, 7335), (151321, 68095), (157609, 7881), (160801, 72361), (167281, 75277), (175561, 79003), (177241, 79759), (185761, 83593), (187489, 9375), (192721, 86725), (196249, 9813), (201601, 90721), (208849, 10443), (212521, 95635), (214369, 10719), (218089, 10905), (229441, 103249), (237169, 11859), (241081, 108487), (249001, 112051)])
set_option maxRecDepth 4096 in
def mr12 : MRow := (12, [(13, 0), (17, 14), (19, 14), (23, 13), (29, 9), (31, 7), (35, 2), (37, 36), (41, 33), (43, 31), (47, 26), (53, 16), (55, 12), (59, 3), (61, 59), (67, 48), (71, 39), (73, 34), (77, 23), (79, 17), (83, 4), (89, 71), (97, 45), (101, 30), (103, 22), (107, 5), (109, 105), (113, 90), (127, 27)], [(25, 12), (49, 23), (121, 56), (169, 78), (289, 133), (361, 166), (529, 243), (841, 386), (961, 441), (1369, 628), (1681, 771), (1849, 848), (2209, 1013), (2809, 1288), (3481, 1596), (3721, 1706), (4489, 2058), (5041, 2311), (5329, 2443), (6241, 2861), (6889, 3158), (7921, 3631), (9409, 4313), (10201, 4676), (10609, 4863), (11449, 5248), (11881, 5446), (12769, 5853), (16129, 7393), (17161, 7866), (18769, 8603), (19321, 8856), (22201, 10176), (22801, 10451), (24649, 11298), (26569, 12178), (27889, 12783), (29929, 13718), (32041, 14686), (32761, 15016), (36481, 16721), (37249, 17073), (38809, 17788), (39601, 18151), (44521, 20406), (49729, 22793), (51529, 23618), (52441, 24036), (54289, 24883), (57121, 26181), (58081, 26621), (63001, 28876), (66049, 30273), (69169, 31703), (72361, 33166), (73441, 33661), (76729, 35168), (78961, 36191), (80089, 36708), (85849, 39348), (94249, 43198), (96721, 44331), (97969, 44903), (100489, 46058), (109561, 50216), (113569, 52053), (120409, 55188), (121801, 55826), (124609, 57113), (128881, 59071), (134689, 61733), (139129, 63768), (143641, 65836), (146689, 67233), (151321, 69356), (157609, 72238), (160801, 73701), (167281, 76671), (175561, 80466), (177241, 81236), (185761, 85141), (187489, 85933), (192721, 88331), (196249, 89948), (201601, 92401), (208849, 95723), (212521, 97406), (214369, 98253), (218089, 99958), (229441, 105161), (237169, 108703), (241081, 110496), (249001, 114126)])
set_option maxRecDepth 4096 in
def mr11 : MRow := (11, [(7, 5), (13, 10), (15, 6), (17, 16), (19, 4), (23, 11), (29, 19), (31, 9), (37, 14), (41, 8), (43, 24), (47, 39), (53, 15), (59, 22), (61, 56), (67, 31), (71, 7), (73, 47), (79, 58), (83, 76), (89, 41), (97, 27), (101, 74), (103, 38), (107, 20), (109, 60), (113, 93), (127, 116)], [(2, 0), (9, 3), (25, 21), (49, 5), (169, 62), (289, 237), (361, 99), (529, 241), (841, 77), (961, 350), (1369, 125), (1681, 459), (1849, 841), (2209, 603), (2809, 1022), (3481, 317), (3721, 3045), (4489, 2041), (5041, 4125), (5329, 485), (6241, 2270), (6889, 5637), (7921, 3601), (9409, 3422), (10201, 3710), (10609, 965), (11449, 3123), (11881, 5401), (12769, 3483), (16129, 13197), (17161, 7801), (18769, 15357), (19321, 1757), (22201, 18165), (22801, 6219), (24649, 6723), (26569, 9662), (27889, 10142), (29929, 8163), (32041, 8739), (32761, 26805), (36481, 3317), (37249, 30477), (38809, 17641), (39601, 18001), (44521, 16190), (49729, 13563), (51529, 4685), (52441, 19070), (54289, 19742), (57121, 15579), (58081, 26401), (63001, 22910), (66049, 6005), (69169, 31441), (72361, 59205), (73441, 6677), (76729, 27902), (78961, 64605), (80089, 21843), (85849, 7805), (94249, 42841), (96721, 26379), (97969, 80157), (100489, 36542), (109561, 49801), (113569, 10325), (120409, 98517), (121801, 33219), (124609, 56641), (128881, 11717), (134689, 12245), (139129, 63241), (143641, 117525), (146689, 53342), (151321, 13757), (157609, 71641), (160801, 131565), (167281, 60830), (175561, 79801), (177241, 48339), (185761, 67550), (187489, 17045), (192721, 87601), (196249, 53523), (201601, 73310), (208849, 170877), (212521, 96601), (214369, 97441), (218089, 178437), (229441, 187725), (237169, 64683), (241081, 21917), (249001, 22637)])
set_option maxRecDepth 4096 in
def mr14 : MRow := (14, [(15, 0), (17, 6), (19, 8), (23, 3), (29, 14), (31, 26), (33, 30), (37, 23), (39, 27), (41, 2), (43, 42), (47, 19), (53, 10), (55, 30), (59, 49), (61, 55), (65, 40), (67, 46), (71, 69), (73, 24), (79, 9), (83, 45), (89, 80), (97, 4), (101, 33), (103, 41), (107, 12), (109, 20), (113, 53), (127, 123)], [(9, 6), (25, 5), (121, 74), (169, 79), (289, 176), (361, 65), (529, 95), (841, 391), (961, 584), (1369, 245), (1681, 781), (1849, 859), (2209, 395), (2809, 1706), (3481, 2114), (3721, 665), (4489, 2726), (5041, 2341), (5329, 3236), (6241, 1115), (6889, 3199), (7921, 1415), (9409, 4369), (10201, 6194), (10609, 1895), (11449, 2045), (11881, 7214), (12769, 5929), (16129, 7489), (17161, 3065), (18769, 11396), (19321, 8971), (22201, 3965), (22801, 13844), (24649, 14966), (26569, 4745), (27889, 12949), (29929, 5345), (32041, 19454), (32761, 15211), (36481, 6515), (37249, 22616), (38809, 18019), (39601, 24044), (44521, 20671), (49729, 23089), (51529, 31286), (52441, 9365), (54289, 9695), (57121, 26521), (58081, 35264), (63001, 29251), (66049, 11795), (69169, 41996), (72361, 43934), (73441, 13115), (76729, 46586), (78961, 36661), (80089, 48626), (85849, 39859), (94249, 43759), (96721, 58724), (97969, 17495), (100489, 17945), (109561, 19565), (113569, 52729), (120409, 73106), (121801, 56551), (124609, 75656), (128881, 23015), (134689, 81776), (139129, 24845), (143641, 66691), (146689, 26195), (151321, 91874), (157609, 28145), (160801, 28715), (167281, 101564), (175561, 81511), (177241, 82291), (185761, 112784), (187489, 87049), (192721, 34415), (196249, 35045), (201601, 93601), (208849, 37295), (212521, 98671), (214369, 99529), (218089, 38945), (229441, 139304), (237169, 143996), (241081, 111931), (249001, 44465)])
set_option maxRecDepth 4096 in
def mr15 : MRow := (15, [(11, 2), (13, 4), (17, 13), (19, 17), (23, 22), (29, 16), (31, 15), (37, 3), (41, 6), (43, 12), (47, 35), (53, 50), (59, 32), (61, 29), (67, 5), (71, 10), (73, 20), (79, 69), (83, 78), (89, 48), (97, 7), (101, 14), (103, 28), (107, 79), (109, 95), (113, 106), (127, 9)], [(2, 0), (49, 43), (121, 57), (169, 147), (289, 251), (361, 169), (529, 459), (841, 393), (961, 449), (1369, 1187), (1681, 785), (1849, 1603), (2209, 1915), (2809, 2435), (3481, 1625), (3721, 1737), (4489, 3891), (5041, 2353), (5329, 4619), (6241, 2913), (6889, 5971), (7921, 3697), (9409, 8155), (10201, 4761), (10609, 9195), (11449, 9923), (11881, 5545), (12769, 11067), (16129, 13979), (17161, 8009), (18769, 16267), (19321, 9017), (22201, 10361), (22801, 10641), (24649, 21363), (26569, 23027), (27889, 24171), (29929, 25939), (32041, 14953), (32761, 15289), (36481, 17025), (37249, 32283), (38809, 33635), (39601, 18481), (44521, 20777), (49729, 43099), (51529, 44659), (52441, 24473), (54289, 47051), (57121, 26657), (58081, 27105), (63001, 29401), (66049, 57243), (69169, 59947), (72361, 33769), (73441, 34273), (76729, 66499), (78961, 36849), (80089, 69411), (85849, 74403), (94249, 81683), (96721, 45137), (97969, 84907), (100489, 87091), (109561, 51129), (113569, 98427), (120409, 104355), (121801, 56841), (124609, 107995), (128881, 60145), (134689, 116731), (139129, 120579), (143641, 67033), (146689, 127131), (151321, 70617), (157609, 136595), (160801, 75041), (167281, 78065), (175561, 81929), (177241, 82713), (185761, 86689), (187489, 162491), (192721, 89937), (196249, 170083), (201601, 94081), (208849, 181003), (212521, 99177), (214369, 185787), (218089, 189011), (229441, 107073), (237169, 205547), (241081, 112505), (249001, 116201)])
set_option maxRecDepth 4096 in
def mr16 : MRow := (16, [(17, 0), (19, 13), (21, 13), (23, 7), (29, 25), (31, 17), (33, 16), (35, 6), (37, 4), (39, 31), (41, 30), (43, 18), (47, 2), (53, 32), (55, 16), (59, 54), (61, 52), (65, 31), (67, 11), (71, 56), (73, 53), (77, 27), (79, 3), (83, 55), (89, 20), (91, 83), (97, 46), (101, 10), (103, 81), (107, 44), (109, 38), (113, 110), (127, 68)], [(9, 7), (25, 6), (49, 48), (121, 27), (169, 122), (289, 136), (361, 260), (529, 513), (841, 605), (961, 451), (1369, 300), (1681, 1629), (1849, 405), (2209, 1036), (2809, 615), (3481, 762), (3721, 2675), (4489, 3227), (5041, 4884), (5329, 5163), (6241, 2926), (6889, 4952), (7921, 7674), (9409, 4411), (10201, 2232), (10609, 10278), (11449, 2505), (11881, 8540), (12769, 5986), (16129, 7561), (17161, 12335), (18769, 18183), (19321, 4227), (22201, 4857), (22801, 22089), (24649, 17717), (26569, 19097), (27889, 27018), (29929, 21512), (32041, 23030), (32761, 7167), (36481, 17101), (37249, 17461), (38809, 8490), (39601, 38364), (44521, 32000), (49729, 23311), (51529, 37037), (52441, 11472), (54289, 52593), (57121, 26776), (58081, 27226), (63001, 13782), (66049, 30961), (69169, 67008), (72361, 52010), (73441, 34426), (76729, 16785), (78961, 76494), (80089, 17520), (85849, 18780), (94249, 67742), (96721, 93699), (97969, 94908), (100489, 72227), (109561, 23967), (113569, 53236), (120409, 26340), (121801, 87545), (124609, 58411), (128881, 124854), (134689, 63136), (139129, 30435), (143641, 31422), (146689, 68761), (151321, 33102), (157609, 113282), (160801, 75376), (167281, 162054), (175561, 126185), (177241, 38772), (185761, 87076), (187489, 87886), (192721, 186699), (196249, 42930), (201601, 94501), (208849, 202323), (212521, 152750), (214369, 100486), (218089, 156752), (229441, 107551), (237169, 229758), (241081, 52737), (249001, 178970)])
set_option maxRecDepth 4096 in
def mr18 : MRow := (18, [(19, 0), (23, 5), (29, 11), (31, 10), (35, 19), (37, 18), (41, 29), (43, 28), (47, 41), (53, 2), (55, 54), (59, 12), (61, 9), (65, 24), (67, 21), (71, 38), (73, 35), (77, 54), (79, 51), (83, 72), (85, 69), (89, 3), (91, 89), (97, 14), (101, 37), (103, 32), (107, 57), (109, 52), (113, 79), (119, 103), (127, 124)], [(25, 4), (49, 40), (121, 98), (169, 24), (289, 137), (361, 171), (529, 74), (841, 678), (961, 134), (1369, 647), (1681, 234), (1849, 1490), (2209, 1780), (2809, 1327), (3481, 484), (3721, 2998), (4489, 624), (5041, 2381), (5329, 2517), (6241, 5028), (6889, 5550), (7921, 3741), (9409, 7580), (10201, 8218), (10609, 1474), (11449, 5407), (11881, 5611), (12769, 1774), (16129, 7617), (17161, 2384), (18769, 15120), (19321, 2684), (22201, 3084), (22801, 18368), (24649, 3424), (26569, 12547), (27889, 3874), (29929, 24110), (32041, 15131), (32761, 15471), (36481, 29388), (37249, 5174), (38809, 18327), (39601, 18701), (44521, 6184), (49729, 40060), (51529, 41510), (52441, 7284), (54289, 25637), (57121, 7934), (58081, 46788), (63001, 29751), (66049, 9174), (69169, 55720), (72361, 34171), (73441, 34681), (76729, 61810), (78961, 63608), (80089, 11124), (85849, 11924), (94249, 44507), (96721, 13434), (97969, 78920), (100489, 80950), (109561, 88258), (113569, 15774), (120409, 16724), (121801, 98118), (124609, 100380), (128881, 60861), (134689, 108500), (139129, 19324), (143641, 67831), (146689, 20374), (151321, 121898), (157609, 74427), (160801, 22334), (167281, 23234), (175561, 24384), (177241, 142778), (185761, 87721), (187489, 88537), (192721, 155248), (196249, 158090), (201601, 95201), (208849, 168240), (212521, 171198), (214369, 29774), (218089, 102987), (229441, 184828), (237169, 111997), (241081, 33484), (249001, 34584)])
set_option maxRecDepth 4096 in
def mr20 : MRow := (20, [(21, 0), (23, 8), (29, 23), (31, 23), (33, 3), (37, 7), (39, 21), (41, 20), (43, 36), (47, 44), (51, 12), (53, 31), (57, 39), (59, 2), (61, 60), (67, 29), (71, 52), (73, 6), (77, 14), (79, 42), (83, 69), (89, 25), (91, 21), (97, 66), (101, 99), (103, 34), (107, 46), (109, 85), (113, 9), (119, 63), (127, 118)], [(9, 3), (49, 14), (121, 58), (169, 47), (289, 80), (361, 172), (529, 146), (841, 400), (961, 457), (1369, 377), (1681, 799), (1849, 509), (2209, 608), (2809, 773), (3481, 1654), (3721, 1768), (4489, 1235), (5041, 2395), (5329, 1466), (6241, 2965), (6889, 1895), (7921, 3763), (9409, 2588), (10201, 4846), (10609, 2918), (11449, 3149), (11881, 5644), (12769, 3512), (16129, 4436), (17161, 8152), (18769, 5162), (19321, 9178), (22201, 10546), (22801, 10831), (24649, 6779), (26569, 7307), (27889, 7670), (29929, 8231), (32041, 15220), (32761, 15562), (36481, 17329), (37249, 10244), (38809, 10673), (39601, 18811), (44521, 21148), (49729, 13676), (51529, 14171), (52441, 24910), (54289, 14930), (57121, 27133), (58081, 27589), (63001, 29926), (66049, 18164), (69169, 19022), (72361, 34372), (73441, 34885), (76729, 21101), (78961, 37507), (80089, 22025), (85849, 23609), (94249, 25919), (96721, 45943), (97969, 26942), (100489, 27635), (109561, 52042), (113569, 31232), (120409, 33113), (121801, 57856), (124609, 34268), (128881, 61219), (134689, 37040), (139129, 38261), (143641, 68230), (146689, 40340), (151321, 71878), (157609, 43343), (160801, 76381), (167281, 79459), (175561, 83392), (177241, 84190), (185761, 88237), (187489, 51560), (192721, 91543), (196249, 53969), (201601, 95761), (208849, 57434), (212521, 100948), (214369, 58952), (218089, 59975), (229441, 108985), (237169, 65222), (241081, 114514), (249001, 118276)])
set_option maxRecDepth 4096 in
def mr13 : MRow := (13, [(7, 0), (11, 9), (15, 4), (17, 11), (19, 2), (23, 20), (29, 5), (31, 22), (37, 29), (41, 10), (43, 27), (47, 15), (53, 25), (59, 55), (61, 24), (67, 16), (71, 6), (73, 23), (79, 37), (83, 58), (89, 69), (97, 8), (101, 86), (103, 56), (107, 17), (109, 76), (113, 44), (127, 108)], [(2, 1), (9, 4), (25, 14), (49, 42), (121, 75), (289, 45), (361, 306), (529, 204), (841, 324), (961, 518), (1369, 843), (1681, 1035), (1849, 285), (2209, 1190), (2809, 1297), (3481, 2946), (3721, 573), (4489, 2763), (5041, 4266), (5329, 2870), (6241, 2881), (6889, 3710), (7921, 4875), (9409, 7962), (10201, 3924), (10609, 4897), (11449, 4404), (11881, 6398), (12769, 1965), (16129, 6204), (17161, 7921), (18769, 15882), (19321, 2973), (22201, 18786), (22801, 12278), (24649, 11377), (26569, 22482), (27889, 17163), (29929, 4605), (32041, 12324), (32761, 15121), (36481, 5613), (37249, 22923), (38809, 23883), (39601, 6093), (44521, 17124), (49729, 30603), (51529, 43602), (52441, 28238), (54289, 25057), (57121, 30758), (58081, 49146), (63001, 9693), (66049, 25404), (69169, 26604), (72361, 11133), (73441, 45195), (76729, 11805), (78961, 42518), (80089, 30804), (85849, 72642), (94249, 50750), (96721, 44641), (97969, 45217), (100489, 54110), (109561, 92706), (113569, 52417), (120409, 18525), (121801, 74955), (124609, 76683), (128881, 69398), (134689, 51804), (139129, 21405), (143641, 88395), (146689, 124122), (151321, 69841), (157609, 133362), (160801, 98955), (167281, 141546), (175561, 67524), (177241, 95438), (185761, 114315), (187489, 28845), (192721, 74124), (196249, 90577), (201601, 170586), (208849, 128523), (212521, 179826), (214369, 115430), (218089, 100657), (229441, 141195), (237169, 200682), (241081, 92724), (249001, 134078)])
def mRows : List MRow := [mr1, mr2, mr3, mr4, mr6, mr7, mr8, mr10, mr12, mr11, mr14, mr15, mr16, mr18, mr20, mr13]
end Brennan

end

/-! ## Certification of the tables -/

section

namespace Brennan

def mQList : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]

set_option maxRecDepth 4096 in
theorem mQ_eq : (List.range 500).filter aptPrime = mQList := by decide +kernel

theorem mQ_spec (q : Nat) (hp : q.Prime) (hq : q < 500) : q ∈ mQList := by
  rw [← mQ_eq]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hq,(aptPrime_spec q (by omega)).mpr hp⟩

def mKs : List Nat := [1, 2, 3, 4, 6, 7, 8, 10, 12, 11, 14, 15, 16, 18, 20, 13]

theorem mPreCheck : mPre.all mPreOK = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem mRowCheck : mRows.all (mRowOK mQList mKs) = true := by
  have r1 : mRowOK mQList mKs mr1 = true := by decide +kernel
  have r2 : mRowOK mQList mKs mr2 = true := by decide +kernel
  have r3 : mRowOK mQList mKs mr3 = true := by decide +kernel
  have r4 : mRowOK mQList mKs mr4 = true := by decide +kernel
  have r6 : mRowOK mQList mKs mr6 = true := by decide +kernel
  have r7 : mRowOK mQList mKs mr7 = true := by decide +kernel
  have r8 : mRowOK mQList mKs mr8 = true := by decide +kernel
  have r10 : mRowOK mQList mKs mr10 = true := by decide +kernel
  have r12 : mRowOK mQList mKs mr12 = true := by decide +kernel
  have r11 : mRowOK mQList mKs mr11 = true := by decide +kernel
  have r14 : mRowOK mQList mKs mr14 = true := by decide +kernel
  have r15 : mRowOK mQList mKs mr15 = true := by decide +kernel
  have r16 : mRowOK mQList mKs mr16 = true := by decide +kernel
  have r18 : mRowOK mQList mKs mr18 = true := by decide +kernel
  have r20 : mRowOK mQList mKs mr20 = true := by decide +kernel
  have r13 : mRowOK mQList mKs mr13 = true := by decide +kernel
  simp only [mRows, List.all_cons, List.all_nil, r1, r2, r3, r4, r6, r7, r8, r10, r12, r11, r14, r15, r16, r18, r20, r13, Bool.and_true]

end Brennan

end

/-! ## Coverage of the finite range -/

section

namespace Brennan

/-- Partition long ranges so the kernel can release each computation
as soon as it has checked the corresponding subinterval. -/
theorem splitAt (b : Nat) {a c : Nat} {ks : List Nat}
    (left : highCheck apTest ks a b = true) (right : highCheck apTest ks b c = true) :
    highCheck apTest ks a c = true :=
  highCheck_join left right

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
theorem highOK : highCheck apTest mKs 500 65536 = true := by
  refine (splitAt 1800
    (highCheck_cons
    (splitAt 757
    (splitAt 599 (splitAt 541 (splitAt 521 ?_ ?_) (splitAt 563 ?_ (splitAt 577 ?_ ?_))) (splitAt 659 (splitAt 613 ?_ (splitAt 641 ?_ ?_)) (splitAt 683 ?_ (splitAt 727 ?_ ?_))))
    (splitAt 1087 (splitAt 883 (splitAt 809 ?_ (splitAt 839 ?_ ?_)) (splitAt 947 ?_ (splitAt 1013 ?_ ?_))) (splitAt 1427 (splitAt 1171 ?_ (splitAt 1283 ?_ ?_)) (splitAt 1559 ?_ (splitAt 1747 ?_ ?_)))))
    (highCheck_cons
    (splitAt 757
    (splitAt 599 (splitAt 541 (splitAt 521 ?_ ?_) (splitAt 563 ?_ (splitAt 577 ?_ ?_))) (splitAt 659 (splitAt 613 ?_ (splitAt 641 ?_ ?_)) (splitAt 683 ?_ (splitAt 727 ?_ ?_))))
    (splitAt 1087 (splitAt 883 (splitAt 809 ?_ (splitAt 839 ?_ ?_)) (splitAt 947 ?_ (splitAt 1013 ?_ ?_))) (splitAt 1427 (splitAt 1171 ?_ (splitAt 1283 ?_ ?_)) (splitAt 1559 ?_ (splitAt 1747 ?_ ?_)))))
    (highCheck_cons
    (splitAt 757
    (splitAt 599 (splitAt 541 (splitAt 521 ?_ ?_) (splitAt 563 ?_ (splitAt 577 ?_ ?_))) (splitAt 659 (splitAt 613 ?_ (splitAt 641 ?_ ?_)) (splitAt 683 ?_ (splitAt 727 ?_ ?_))))
    (splitAt 1087 (splitAt 883 (splitAt 809 ?_ (splitAt 839 ?_ ?_)) (splitAt 947 ?_ (splitAt 1013 ?_ ?_))) (splitAt 1427 (splitAt 1171 ?_ (splitAt 1283 ?_ ?_)) (splitAt 1559 ?_ (splitAt 1747 ?_ ?_)))))
    (highCheck_cons
    (splitAt 757
    (splitAt 599 (splitAt 541 (splitAt 521 ?_ ?_) (splitAt 563 ?_ (splitAt 577 ?_ ?_))) (splitAt 659 (splitAt 613 ?_ (splitAt 641 ?_ ?_)) (splitAt 683 ?_ (splitAt 727 ?_ ?_))))
    (splitAt 1087 (splitAt 883 (splitAt 809 ?_ (splitAt 839 ?_ ?_)) (splitAt 947 ?_ (splitAt 1013 ?_ ?_))) (splitAt 1427 (splitAt 1171 ?_ (splitAt 1283 ?_ ?_)) (splitAt 1559 ?_ (splitAt 1747 ?_ ?_)))))
    (highCheck_cons
    (splitAt 757
    (splitAt 599 (splitAt 541 (splitAt 521 ?_ ?_) (splitAt 563 ?_ (splitAt 577 ?_ ?_))) (splitAt 659 (splitAt 613 ?_ (splitAt 641 ?_ ?_)) (splitAt 683 ?_ (splitAt 727 ?_ ?_))))
    (splitAt 1087 (splitAt 883 (splitAt 809 ?_ (splitAt 839 ?_ ?_)) (splitAt 947 ?_ (splitAt 1013 ?_ ?_))) (splitAt 1427 (splitAt 1171 ?_ (splitAt 1283 ?_ ?_)) (splitAt 1559 ?_ (splitAt 1747 ?_ ?_)))))
    (highCheck_cons
    (splitAt 757
    (splitAt 599 (splitAt 541 (splitAt 521 ?_ ?_) (splitAt 563 ?_ (splitAt 577 ?_ ?_))) (splitAt 659 (splitAt 613 ?_ (splitAt 641 ?_ ?_)) (splitAt 683 ?_ (splitAt 727 ?_ ?_))))
    (splitAt 1087 (splitAt 883 (splitAt 809 ?_ (splitAt 839 ?_ ?_)) (splitAt 947 ?_ (splitAt 1013 ?_ ?_))) (splitAt 1427 (splitAt 1171 ?_ (splitAt 1283 ?_ ?_)) (splitAt 1559 ?_ (splitAt 1747 ?_ ?_)))))
    (highCheck_cons
    (splitAt 757
    (splitAt 599 (splitAt 541 (splitAt 521 ?_ ?_) (splitAt 563 ?_ (splitAt 577 ?_ ?_))) (splitAt 659 (splitAt 613 ?_ (splitAt 641 ?_ ?_)) (splitAt 683 ?_ (splitAt 727 ?_ ?_))))
    (splitAt 1087 (splitAt 883 (splitAt 809 ?_ (splitAt 839 ?_ ?_)) (splitAt 947 ?_ (splitAt 1013 ?_ ?_))) (splitAt 1427 (splitAt 1171 ?_ (splitAt 1283 ?_ ?_)) (splitAt 1559 ?_ (splitAt 1747 ?_ ?_)))))
    (highCheck_cons
    (splitAt 757
    (splitAt 599 (splitAt 541 (splitAt 521 ?_ ?_) (splitAt 563 ?_ (splitAt 577 ?_ ?_))) (splitAt 659 (splitAt 613 ?_ (splitAt 641 ?_ ?_)) (splitAt 683 ?_ (splitAt 727 ?_ ?_))))
    (splitAt 1087 (splitAt 883 (splitAt 809 ?_ (splitAt 839 ?_ ?_)) (splitAt 947 ?_ (splitAt 1013 ?_ ?_))) (splitAt 1427 (splitAt 1171 ?_ (splitAt 1283 ?_ ?_)) (splitAt 1559 ?_ (splitAt 1747 ?_ ?_)))))
    (highCheck_cons
    (splitAt 757
    (splitAt 599 (splitAt 541 (splitAt 521 ?_ ?_) (splitAt 563 ?_ (splitAt 577 ?_ ?_))) (splitAt 659 (splitAt 613 ?_ (splitAt 641 ?_ ?_)) (splitAt 683 ?_ (splitAt 727 ?_ ?_))))
    (splitAt 1087 (splitAt 883 (splitAt 809 ?_ (splitAt 839 ?_ ?_)) (splitAt 947 ?_ (splitAt 1013 ?_ ?_))) (splitAt 1427 (splitAt 1171 ?_ (splitAt 1283 ?_ ?_)) (splitAt 1559 ?_ (splitAt 1747 ?_ ?_)))))
    (highCheck_cons
    (splitAt 757
    (splitAt 599 (splitAt 541 (splitAt 521 ?_ ?_) (splitAt 563 ?_ (splitAt 577 ?_ ?_))) (splitAt 659 (splitAt 613 ?_ (splitAt 641 ?_ ?_)) (splitAt 683 ?_ (splitAt 727 ?_ ?_))))
    (splitAt 1087 (splitAt 883 (splitAt 809 ?_ (splitAt 839 ?_ ?_)) (splitAt 947 ?_ (splitAt 1013 ?_ ?_))) (splitAt 1427 (splitAt 1171 ?_ (splitAt 1283 ?_ ?_)) (splitAt 1559 ?_ (splitAt 1747 ?_ ?_)))))
    (highCheck_cons
    (splitAt 757
    (splitAt 599 (splitAt 541 (splitAt 521 ?_ ?_) (splitAt 563 ?_ (splitAt 577 ?_ ?_))) (splitAt 659 (splitAt 613 ?_ (splitAt 641 ?_ ?_)) (splitAt 683 ?_ (splitAt 727 ?_ ?_))))
    (splitAt 1087 (splitAt 883 (splitAt 809 ?_ (splitAt 839 ?_ ?_)) (splitAt 947 ?_ (splitAt 1013 ?_ ?_))) (splitAt 1427 (splitAt 1171 ?_ (splitAt 1283 ?_ ?_)) (splitAt 1559 ?_ (splitAt 1747 ?_ ?_)))))
    (highCheck_cons
    (splitAt 757
    (splitAt 599 (splitAt 541 (splitAt 521 ?_ ?_) (splitAt 563 ?_ (splitAt 577 ?_ ?_))) (splitAt 659 (splitAt 613 ?_ (splitAt 641 ?_ ?_)) (splitAt 683 ?_ (splitAt 727 ?_ ?_))))
    (splitAt 1087 (splitAt 883 (splitAt 809 ?_ (splitAt 839 ?_ ?_)) (splitAt 947 ?_ (splitAt 1013 ?_ ?_))) (splitAt 1427 (splitAt 1171 ?_ (splitAt 1283 ?_ ?_)) (splitAt 1559 ?_ (splitAt 1747 ?_ ?_)))))
    (highCheck_cons
    (splitAt 757
    (splitAt 599 (splitAt 541 (splitAt 521 ?_ ?_) (splitAt 563 ?_ (splitAt 577 ?_ ?_))) (splitAt 659 (splitAt 613 ?_ (splitAt 641 ?_ ?_)) (splitAt 683 ?_ (splitAt 727 ?_ ?_))))
    (splitAt 1087 (splitAt 883 (splitAt 809 ?_ (splitAt 839 ?_ ?_)) (splitAt 947 ?_ (splitAt 1013 ?_ ?_))) (splitAt 1427 (splitAt 1171 ?_ (splitAt 1283 ?_ ?_)) (splitAt 1559 ?_ (splitAt 1747 ?_ ?_)))))
    (highCheck_cons
    (splitAt 757
    (splitAt 599 (splitAt 541 (splitAt 521 ?_ ?_) (splitAt 563 ?_ (splitAt 577 ?_ ?_))) (splitAt 659 (splitAt 613 ?_ (splitAt 641 ?_ ?_)) (splitAt 683 ?_ (splitAt 727 ?_ ?_))))
    (splitAt 1087 (splitAt 883 (splitAt 809 ?_ (splitAt 839 ?_ ?_)) (splitAt 947 ?_ (splitAt 1013 ?_ ?_))) (splitAt 1427 (splitAt 1171 ?_ (splitAt 1283 ?_ ?_)) (splitAt 1559 ?_ (splitAt 1747 ?_ ?_)))))
    (highCheck_cons
    (splitAt 757
    (splitAt 599 (splitAt 541 (splitAt 521 ?_ ?_) (splitAt 563 ?_ (splitAt 577 ?_ ?_))) (splitAt 659 (splitAt 613 ?_ (splitAt 641 ?_ ?_)) (splitAt 683 ?_ (splitAt 727 ?_ ?_))))
    (splitAt 1087 (splitAt 883 (splitAt 809 ?_ (splitAt 839 ?_ ?_)) (splitAt 947 ?_ (splitAt 1013 ?_ ?_))) (splitAt 1427 (splitAt 1171 ?_ (splitAt 1283 ?_ ?_)) (splitAt 1559 ?_ (splitAt 1747 ?_ ?_)))))
    (splitAt 757
    (splitAt 599 (splitAt 541 (splitAt 521 ?_ ?_) (splitAt 563 ?_ (splitAt 577 ?_ ?_))) (splitAt 659 (splitAt 613 ?_ (splitAt 641 ?_ ?_)) (splitAt 683 ?_ (splitAt 727 ?_ ?_))))
    (splitAt 1087 (splitAt 883 (splitAt 809 ?_ (splitAt 839 ?_ ?_)) (splitAt 947 ?_ (splitAt 1013 ?_ ?_))) (splitAt 1427 (splitAt 1171 ?_ (splitAt 1283 ?_ ?_)) (splitAt 1559 ?_ (splitAt 1747 ?_ ?_))))))))))))))))))))
    (splitAt 22063
    (splitAt 5743
      (splitAt 2789
        (splitAt 2213
          (splitAt 1997
            (splitAt 1877
              (splitAt 1831 (splitAt 1811 ?_ (splitAt 1823 ?_ ?_)) (splitAt 1861 ?_ (splitAt 1871 ?_ ?_)))
              (splitAt 1931 (splitAt 1889 ?_ (splitAt 1907 ?_ ?_)) (splitAt 1973 (splitAt 1949 ?_ ?_) (splitAt 1987 ?_ ?_))))
            (splitAt 2089
              (splitAt 2029 (splitAt 2003 ?_ (splitAt 2017 ?_ ?_)) (splitAt 2069 (splitAt 2053 ?_ ?_) (splitAt 2083 ?_ ?_)))
              (splitAt 2137 (splitAt 2111 ?_ (splitAt 2129 ?_ ?_)) (splitAt 2161 (splitAt 2143 ?_ ?_) (splitAt 2203 ?_ ?_)))))
          (splitAt 2441
            (splitAt 2297
              (splitAt 2267 (splitAt 2237 ?_ (splitAt 2243 ?_ ?_)) (splitAt 2273 ?_ (splitAt 2287 ?_ ?_)))
              (splitAt 2357 (splitAt 2311 ?_ (splitAt 2341 ?_ ?_)) (splitAt 2393 (splitAt 2381 ?_ ?_) (splitAt 2417 ?_ ?_))))
            (splitAt 2647
              (splitAt 2539 (splitAt 2467 ?_ (splitAt 2503 ?_ ?_)) (splitAt 2591 (splitAt 2551 ?_ ?_) (splitAt 2617 ?_ ?_)))
              (splitAt 2693 (splitAt 2663 ?_ (splitAt 2683 ?_ ?_)) (splitAt 2729 (splitAt 2711 ?_ ?_) (splitAt 2749 ?_ ?_))))))
        (splitAt 3851
          (splitAt 3253
            (splitAt 2971
              (splitAt 2879 (splitAt 2803 ?_ (splitAt 2843 ?_ ?_)) (splitAt 2909 ?_ (splitAt 2953 ?_ ?_)))
              (splitAt 3083 (splitAt 3019 ?_ (splitAt 3049 ?_ ?_)) (splitAt 3169 (splitAt 3121 ?_ ?_) (splitAt 3209 ?_ ?_))))
            (splitAt 3533
              (splitAt 3361 (splitAt 3301 ?_ (splitAt 3329 ?_ ?_)) (splitAt 3461 (splitAt 3407 ?_ ?_) (splitAt 3499 ?_ ?_)))
              (splitAt 3643 (splitAt 3559 ?_ (splitAt 3607 ?_ ?_)) (splitAt 3739 (splitAt 3697 ?_ ?_) (splitAt 3797 ?_ ?_)))))
          (splitAt 4663
            (splitAt 4229
              (splitAt 4003 (splitAt 3907 ?_ (splitAt 3931 ?_ ?_)) (splitAt 4099 (splitAt 4049 ?_ ?_) (splitAt 4157 ?_ ?_)))
              (splitAt 4409 (splitAt 4271 ?_ (splitAt 4339 ?_ ?_)) (splitAt 4523 (splitAt 4463 ?_ ?_) (splitAt 4603 ?_ ?_))))
            (splitAt 5179
              (splitAt 4903 (splitAt 4733 ?_ (splitAt 4801 ?_ ?_)) (splitAt 5011 (splitAt 4957 ?_ ?_) (splitAt 5099 ?_ ?_)))
              (splitAt 5431 (splitAt 5273 ?_ (splitAt 5351 ?_ ?_)) (splitAt 5573 (splitAt 5501 ?_ ?_) (splitAt 5659 ?_ ?_)))))))
      (splitAt 12583
        (splitAt 8669
          (splitAt 6991
            (splitAt 6299
              (splitAt 6029 (splitAt 5839 ?_ (splitAt 5897 ?_ ?_)) (splitAt 6113 ?_ (splitAt 6211 ?_ ?_)))
              (splitAt 6581 (splitAt 6367 ?_ (splitAt 6481 ?_ ?_)) (splitAt 6793 (splitAt 6691 ?_ ?_) (splitAt 6899 ?_ ?_))))
            (splitAt 7789
              (splitAt 7333 (splitAt 7109 ?_ (splitAt 7219 ?_ ?_)) (splitAt 7561 (splitAt 7481 ?_ ?_) (splitAt 7673 ?_ ?_)))
              (splitAt 8167 (splitAt 7907 ?_ (splitAt 8053 ?_ ?_)) (splitAt 8389 (splitAt 8273 ?_ ?_) (splitAt 8539 ?_ ?_)))))
          (splitAt 10477
            (splitAt 9497
              (splitAt 9013 (splitAt 8761 ?_ (splitAt 8887 ?_ ?_)) (splitAt 9281 (splitAt 9157 ?_ ?_) (splitAt 9403 ?_ ?_)))
              (splitAt 9907 (splitAt 9649 ?_ (splitAt 9787 ?_ ?_)) (splitAt 10193 (splitAt 10079 ?_ ?_) (splitAt 10331 ?_ ?_))))
            (splitAt 11549
              (splitAt 10909 (splitAt 10631 ?_ (splitAt 10771 ?_ ?_)) (splitAt 11243 (splitAt 11083 ?_ ?_) (splitAt 11393 ?_ ?_)))
              (splitAt 12007 (splitAt 11719 ?_ (splitAt 11867 ?_ ?_)) (splitAt 12301 (splitAt 12157 ?_ ?_) (splitAt 12457 ?_ ?_))))))
        (splitAt 17053
          (splitAt 14713
            (splitAt 13523
              (splitAt 13009 (splitAt 12721 ?_ (splitAt 12899 ?_ ?_)) (splitAt 13177 ?_ (splitAt 13339 ?_ ?_)))
              (splitAt 14009 (splitAt 13693 ?_ (splitAt 13841 ?_ ?_)) (splitAt 14401 (splitAt 14197 ?_ ?_) (splitAt 14549 ?_ ?_))))
            (splitAt 15791
              (splitAt 15173 (splitAt 14831 ?_ (splitAt 15013 ?_ ?_)) (splitAt 15461 (splitAt 15313 ?_ ?_) (splitAt 15643 ?_ ?_)))
              (splitAt 16349 (splitAt 15971 ?_ (splitAt 16139 ?_ ?_)) (splitAt 16699 (splitAt 16529 ?_ ?_) (splitAt 16903 ?_ ?_)))))
          (splitAt 19571
            (splitAt 18269
              (splitAt 17581 (splitAt 17257 ?_ (splitAt 17419 ?_ ?_)) (splitAt 17957 (splitAt 17783 ?_ ?_) (splitAt 18121 ?_ ?_)))
              (splitAt 18859 (splitAt 18439 ?_ (splitAt 18637 ?_ ?_)) (splitAt 19259 (splitAt 19073 ?_ ?_) (splitAt 19429 ?_ ?_))))
            (splitAt 20857
              (splitAt 20113 (splitAt 19763 ?_ (splitAt 19961 ?_ ?_)) (splitAt 20443 (splitAt 20287 ?_ ?_) (splitAt 20663 ?_ ?_)))
              (splitAt 21383 (splitAt 21017 ?_ (splitAt 21187 ?_ ?_)) (splitAt 21713 (splitAt 21557 ?_ ?_) (splitAt 21871 ?_ ?_))))))))
    (splitAt 43543
      (splitAt 32537
        (splitAt 27197
          (splitAt 24439
            (splitAt 23099
              (splitAt 22619 (splitAt 22229 ?_ (splitAt 22409 ?_ ?_)) (splitAt 22769 ?_ (splitAt 22963 ?_ ?_)))
              (splitAt 23689 (splitAt 23311 ?_ (splitAt 23549 ?_ ?_)) (splitAt 24049 (splitAt 23879 ?_ ?_) (splitAt 24203 ?_ ?_))))
            (splitAt 25867
              (splitAt 25097 (splitAt 24677 ?_ (splitAt 24889 ?_ ?_)) (splitAt 25463 (splitAt 25301 ?_ ?_) (splitAt 25667 ?_ ?_)))
              (splitAt 26423 (splitAt 26041 ?_ (splitAt 26249 ?_ ?_)) (splitAt 26813 (splitAt 26647 ?_ ?_) (splitAt 26987 ?_ ?_)))))
          (splitAt 29759
            (splitAt 28429
              (splitAt 27803 (splitAt 27431 ?_ (splitAt 27653 ?_ ?_)) (splitAt 27997 ?_ (splitAt 28201 ?_ ?_)))
              (splitAt 28933 (splitAt 28597 ?_ (splitAt 28751 ?_ ?_)) (splitAt 29339 (splitAt 29153 ?_ ?_) (splitAt 29537 ?_ ?_))))
            (splitAt 31181
              (splitAt 30389 (splitAt 29989 ?_ (splitAt 30181 ?_ ?_)) (splitAt 30809 (splitAt 30593 ?_ ?_) (splitAt 30983 ?_ ?_)))
              (splitAt 31769 (splitAt 31333 ?_ (splitAt 31567 ?_ ?_)) (splitAt 32191 (splitAt 32027 ?_ ?_) (splitAt 32369 ?_ ?_))))))
        (splitAt 37871
          (splitAt 35081
            (splitAt 33641
              (splitAt 33107 (splitAt 32719 ?_ (splitAt 32939 ?_ ?_)) (splitAt 33329 ?_ (splitAt 33503 ?_ ?_)))
              (splitAt 34283 (splitAt 33851 ?_ (splitAt 34061 ?_ ?_)) (splitAt 34651 (splitAt 34471 ?_ ?_) (splitAt 34847 ?_ ?_))))
            (splitAt 36527
              (splitAt 35729 (splitAt 35279 ?_ (splitAt 35461 ?_ ?_)) (splitAt 36097 (splitAt 35911 ?_ ?_) (splitAt 36307 ?_ ?_)))
              (splitAt 37049 (splitAt 36697 ?_ (splitAt 36877 ?_ ?_)) (splitAt 37489 (splitAt 37277 ?_ ?_) (splitAt 37633 ?_ ?_)))))
          (splitAt 40801
            (splitAt 39313
              (splitAt 38561 (splitAt 38113 ?_ (splitAt 38303 ?_ ?_)) (splitAt 38921 (splitAt 38723 ?_ ?_) (splitAt 39119 ?_ ?_)))
              (splitAt 39887 (splitAt 39509 ?_ (splitAt 39727 ?_ ?_)) (splitAt 40351 (splitAt 40123 ?_ ?_) (splitAt 40559 ?_ ?_))))
            (splitAt 42131
              (splitAt 41357 (splitAt 40973 ?_ (splitAt 41179 ?_ ?_)) (splitAt 41759 (splitAt 41579 ?_ ?_) (splitAt 41947 ?_ ?_)))
              (splitAt 42683 (splitAt 42307 ?_ (splitAt 42463 ?_ ?_)) (splitAt 43049 (splitAt 42841 ?_ ?_) (splitAt 43291 ?_ ?_)))))))
      (splitAt 54629
        (splitAt 49103
          (splitAt 46237
            (splitAt 44741
              (splitAt 44129 (splitAt 43753 ?_ (splitAt 43969 ?_ ?_)) (splitAt 44351 ?_ (splitAt 44543 ?_ ?_)))
              (splitAt 45361 (splitAt 44939 ?_ (splitAt 45161 ?_ ?_)) (splitAt 45821 (splitAt 45589 ?_ ?_) (splitAt 46049 ?_ ?_))))
            (splitAt 47681
              (splitAt 46831 (splitAt 46457 ?_ (splitAt 46649 ?_ ?_)) (splitAt 47297 (splitAt 47093 ?_ ?_) (splitAt 47501 ?_ ?_)))
              (splitAt 48311 (splitAt 47869 ?_ (splitAt 48079 ?_ ?_)) (splitAt 48679 (splitAt 48491 ?_ ?_) (splitAt 48871 ?_ ?_)))))
          (splitAt 51853
            (splitAt 50441
              (splitAt 49669 (splitAt 49277 ?_ (splitAt 49463 ?_ ?_)) (splitAt 50053 (splitAt 49853 ?_ ?_) (splitAt 50261 ?_ ?_)))
              (splitAt 51109 (splitAt 50651 ?_ (splitAt 50891 ?_ ?_)) (splitAt 51479 (splitAt 51307 ?_ ?_) (splitAt 51647 ?_ ?_))))
            (splitAt 53267
              (splitAt 52489 (splitAt 52027 ?_ (splitAt 52249 ?_ ?_)) (splitAt 52889 (splitAt 52691 ?_ ?_) (splitAt 53077 ?_ ?_)))
              (splitAt 53861 (splitAt 53441 ?_ (splitAt 53653 ?_ ?_)) (splitAt 54289 (splitAt 54059 ?_ ?_) (splitAt 54449 ?_ ?_))))))
        (splitAt 59881
          (splitAt 57163
            (splitAt 55843
              (splitAt 55249 (splitAt 54833 ?_ (splitAt 55057 ?_ ?_)) (splitAt 55493 ?_ (splitAt 55681 ?_ ?_)))
              (splitAt 56467 (splitAt 56041 ?_ (splitAt 56239 ?_ ?_)) (splitAt 56813 (splitAt 56633 ?_ ?_) (splitAt 56983 ?_ ?_))))
            (splitAt 58483
              (splitAt 57737 (splitAt 57331 ?_ (splitAt 57559 ?_ ?_)) (splitAt 58147 (splitAt 57943 ?_ ?_) (splitAt 58337 ?_ ?_)))
              (splitAt 59113 (splitAt 58711 ?_ (splitAt 58943 ?_ ?_)) (splitAt 59471 (splitAt 59291 ?_ ?_) (splitAt 59671 ?_ ?_)))))
          (splitAt 62761
            (splitAt 61379
              (splitAt 60509 (splitAt 60091 ?_ (splitAt 60289 ?_ ?_)) (splitAt 60917 (splitAt 60719 ?_ ?_) (splitAt 61141 ?_ ?_)))
              (splitAt 61949 (splitAt 61553 ?_ (splitAt 61717 ?_ ?_)) (splitAt 62327 (splitAt 62129 ?_ ?_) (splitAt 62581 ?_ ?_))))
            (splitAt 64123
              (splitAt 63377 (splitAt 62971 ?_ (splitAt 63149 ?_ ?_)) (splitAt 63697 (splitAt 63533 ?_ ?_) (splitAt 63857 ?_ ?_)))
              (splitAt 64777 (splitAt 64327 ?_ (splitAt 64577 ?_ ?_)) (splitAt 65147 (splitAt 64951 ?_ ?_) (splitAt 65353 ?_ ?_))))))))))
  all_goals decide +kernel

/-- The leaf proposition represents 2^19 consecutive odd candidates. -/
theorem block (a : Nat) (h : mBlock mPre mRows 19 a = true) :
    mRange mPre mRows 19 a (a+1) :=
  mSingle h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
theorem mRangeOK : mRange mPre mRows 19 0 1156 := by
  refine (mJoin
  (mJoin
    (mJoin
      (mJoin
        (mJoin
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 0 ?_) (block 1 ?_)) (mJoin (block 2 ?_) (block 3 ?_))) (mJoin (mJoin (block 4 ?_) (block 5 ?_)) (mJoin (block 6 ?_) (mJoin (block 7 ?_) (block 8 ?_)))))
              (mJoin (mJoin (mJoin (block 9 ?_) (block 10 ?_)) (mJoin (block 11 ?_) (block 12 ?_))) (mJoin (mJoin (block 13 ?_) (block 14 ?_)) (mJoin (block 15 ?_) (mJoin (block 16 ?_) (block 17 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 18 ?_) (block 19 ?_)) (mJoin (block 20 ?_) (block 21 ?_))) (mJoin (mJoin (block 22 ?_) (block 23 ?_)) (mJoin (block 24 ?_) (mJoin (block 25 ?_) (block 26 ?_)))))
              (mJoin (mJoin (mJoin (block 27 ?_) (block 28 ?_)) (mJoin (block 29 ?_) (block 30 ?_))) (mJoin (mJoin (block 31 ?_) (block 32 ?_)) (mJoin (block 33 ?_) (mJoin (block 34 ?_) (block 35 ?_)))))))
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 36 ?_) (block 37 ?_)) (mJoin (block 38 ?_) (block 39 ?_))) (mJoin (mJoin (block 40 ?_) (block 41 ?_)) (mJoin (block 42 ?_) (mJoin (block 43 ?_) (block 44 ?_)))))
              (mJoin (mJoin (mJoin (block 45 ?_) (block 46 ?_)) (mJoin (block 47 ?_) (block 48 ?_))) (mJoin (mJoin (block 49 ?_) (block 50 ?_)) (mJoin (block 51 ?_) (mJoin (block 52 ?_) (block 53 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 54 ?_) (block 55 ?_)) (mJoin (block 56 ?_) (block 57 ?_))) (mJoin (mJoin (block 58 ?_) (block 59 ?_)) (mJoin (block 60 ?_) (mJoin (block 61 ?_) (block 62 ?_)))))
              (mJoin (mJoin (mJoin (block 63 ?_) (block 64 ?_)) (mJoin (block 65 ?_) (block 66 ?_))) (mJoin (mJoin (block 67 ?_) (block 68 ?_)) (mJoin (block 69 ?_) (mJoin (block 70 ?_) (block 71 ?_))))))))
        (mJoin
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 72 ?_) (block 73 ?_)) (mJoin (block 74 ?_) (block 75 ?_))) (mJoin (mJoin (block 76 ?_) (block 77 ?_)) (mJoin (block 78 ?_) (mJoin (block 79 ?_) (block 80 ?_)))))
              (mJoin (mJoin (mJoin (block 81 ?_) (block 82 ?_)) (mJoin (block 83 ?_) (block 84 ?_))) (mJoin (mJoin (block 85 ?_) (block 86 ?_)) (mJoin (block 87 ?_) (mJoin (block 88 ?_) (block 89 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 90 ?_) (block 91 ?_)) (mJoin (block 92 ?_) (block 93 ?_))) (mJoin (mJoin (block 94 ?_) (block 95 ?_)) (mJoin (block 96 ?_) (mJoin (block 97 ?_) (block 98 ?_)))))
              (mJoin (mJoin (mJoin (block 99 ?_) (block 100 ?_)) (mJoin (block 101 ?_) (block 102 ?_))) (mJoin (mJoin (block 103 ?_) (block 104 ?_)) (mJoin (block 105 ?_) (mJoin (block 106 ?_) (block 107 ?_)))))))
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 108 ?_) (block 109 ?_)) (mJoin (block 110 ?_) (block 111 ?_))) (mJoin (mJoin (block 112 ?_) (block 113 ?_)) (mJoin (block 114 ?_) (mJoin (block 115 ?_) (block 116 ?_)))))
              (mJoin (mJoin (mJoin (block 117 ?_) (block 118 ?_)) (mJoin (block 119 ?_) (block 120 ?_))) (mJoin (mJoin (block 121 ?_) (block 122 ?_)) (mJoin (block 123 ?_) (mJoin (block 124 ?_) (block 125 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 126 ?_) (block 127 ?_)) (mJoin (block 128 ?_) (block 129 ?_))) (mJoin (mJoin (block 130 ?_) (block 131 ?_)) (mJoin (block 132 ?_) (mJoin (block 133 ?_) (block 134 ?_)))))
              (mJoin (mJoin (mJoin (block 135 ?_) (block 136 ?_)) (mJoin (block 137 ?_) (block 138 ?_))) (mJoin (mJoin (block 139 ?_) (block 140 ?_)) (mJoin (block 141 ?_) (mJoin (block 142 ?_) (block 143 ?_)))))))))
      (mJoin
        (mJoin
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 144 ?_) (block 145 ?_)) (mJoin (block 146 ?_) (block 147 ?_))) (mJoin (mJoin (block 148 ?_) (block 149 ?_)) (mJoin (block 150 ?_) (mJoin (block 151 ?_) (block 152 ?_)))))
              (mJoin (mJoin (mJoin (block 153 ?_) (block 154 ?_)) (mJoin (block 155 ?_) (block 156 ?_))) (mJoin (mJoin (block 157 ?_) (block 158 ?_)) (mJoin (block 159 ?_) (mJoin (block 160 ?_) (block 161 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 162 ?_) (block 163 ?_)) (mJoin (block 164 ?_) (block 165 ?_))) (mJoin (mJoin (block 166 ?_) (block 167 ?_)) (mJoin (block 168 ?_) (mJoin (block 169 ?_) (block 170 ?_)))))
              (mJoin (mJoin (mJoin (block 171 ?_) (block 172 ?_)) (mJoin (block 173 ?_) (block 174 ?_))) (mJoin (mJoin (block 175 ?_) (block 176 ?_)) (mJoin (block 177 ?_) (mJoin (block 178 ?_) (block 179 ?_)))))))
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 180 ?_) (block 181 ?_)) (mJoin (block 182 ?_) (block 183 ?_))) (mJoin (mJoin (block 184 ?_) (block 185 ?_)) (mJoin (block 186 ?_) (mJoin (block 187 ?_) (block 188 ?_)))))
              (mJoin (mJoin (mJoin (block 189 ?_) (block 190 ?_)) (mJoin (block 191 ?_) (block 192 ?_))) (mJoin (mJoin (block 193 ?_) (block 194 ?_)) (mJoin (block 195 ?_) (mJoin (block 196 ?_) (block 197 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 198 ?_) (block 199 ?_)) (mJoin (block 200 ?_) (block 201 ?_))) (mJoin (mJoin (block 202 ?_) (block 203 ?_)) (mJoin (block 204 ?_) (mJoin (block 205 ?_) (block 206 ?_)))))
              (mJoin (mJoin (mJoin (block 207 ?_) (block 208 ?_)) (mJoin (block 209 ?_) (block 210 ?_))) (mJoin (mJoin (block 211 ?_) (block 212 ?_)) (mJoin (block 213 ?_) (mJoin (block 214 ?_) (block 215 ?_))))))))
        (mJoin
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 216 ?_) (block 217 ?_)) (mJoin (block 218 ?_) (block 219 ?_))) (mJoin (mJoin (block 220 ?_) (block 221 ?_)) (mJoin (block 222 ?_) (mJoin (block 223 ?_) (block 224 ?_)))))
              (mJoin (mJoin (mJoin (block 225 ?_) (block 226 ?_)) (mJoin (block 227 ?_) (block 228 ?_))) (mJoin (mJoin (block 229 ?_) (block 230 ?_)) (mJoin (block 231 ?_) (mJoin (block 232 ?_) (block 233 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 234 ?_) (block 235 ?_)) (mJoin (block 236 ?_) (block 237 ?_))) (mJoin (mJoin (block 238 ?_) (block 239 ?_)) (mJoin (block 240 ?_) (mJoin (block 241 ?_) (block 242 ?_)))))
              (mJoin (mJoin (mJoin (block 243 ?_) (block 244 ?_)) (mJoin (block 245 ?_) (block 246 ?_))) (mJoin (mJoin (block 247 ?_) (block 248 ?_)) (mJoin (block 249 ?_) (mJoin (block 250 ?_) (block 251 ?_)))))))
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 252 ?_) (block 253 ?_)) (mJoin (block 254 ?_) (block 255 ?_))) (mJoin (mJoin (block 256 ?_) (block 257 ?_)) (mJoin (block 258 ?_) (mJoin (block 259 ?_) (block 260 ?_)))))
              (mJoin (mJoin (mJoin (block 261 ?_) (block 262 ?_)) (mJoin (block 263 ?_) (block 264 ?_))) (mJoin (mJoin (block 265 ?_) (block 266 ?_)) (mJoin (block 267 ?_) (mJoin (block 268 ?_) (block 269 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 270 ?_) (block 271 ?_)) (mJoin (block 272 ?_) (block 273 ?_))) (mJoin (mJoin (block 274 ?_) (block 275 ?_)) (mJoin (block 276 ?_) (mJoin (block 277 ?_) (block 278 ?_)))))
              (mJoin (mJoin (mJoin (block 279 ?_) (block 280 ?_)) (mJoin (block 281 ?_) (mJoin (block 282 ?_) (block 283 ?_)))) (mJoin (mJoin (block 284 ?_) (block 285 ?_)) (mJoin (block 286 ?_) (mJoin (block 287 ?_) (block 288 ?_))))))))))
    (mJoin
      (mJoin
        (mJoin
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 289 ?_) (block 290 ?_)) (mJoin (block 291 ?_) (block 292 ?_))) (mJoin (mJoin (block 293 ?_) (block 294 ?_)) (mJoin (block 295 ?_) (mJoin (block 296 ?_) (block 297 ?_)))))
              (mJoin (mJoin (mJoin (block 298 ?_) (block 299 ?_)) (mJoin (block 300 ?_) (block 301 ?_))) (mJoin (mJoin (block 302 ?_) (block 303 ?_)) (mJoin (block 304 ?_) (mJoin (block 305 ?_) (block 306 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 307 ?_) (block 308 ?_)) (mJoin (block 309 ?_) (block 310 ?_))) (mJoin (mJoin (block 311 ?_) (block 312 ?_)) (mJoin (block 313 ?_) (mJoin (block 314 ?_) (block 315 ?_)))))
              (mJoin (mJoin (mJoin (block 316 ?_) (block 317 ?_)) (mJoin (block 318 ?_) (block 319 ?_))) (mJoin (mJoin (block 320 ?_) (block 321 ?_)) (mJoin (block 322 ?_) (mJoin (block 323 ?_) (block 324 ?_)))))))
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 325 ?_) (block 326 ?_)) (mJoin (block 327 ?_) (block 328 ?_))) (mJoin (mJoin (block 329 ?_) (block 330 ?_)) (mJoin (block 331 ?_) (mJoin (block 332 ?_) (block 333 ?_)))))
              (mJoin (mJoin (mJoin (block 334 ?_) (block 335 ?_)) (mJoin (block 336 ?_) (block 337 ?_))) (mJoin (mJoin (block 338 ?_) (block 339 ?_)) (mJoin (block 340 ?_) (mJoin (block 341 ?_) (block 342 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 343 ?_) (block 344 ?_)) (mJoin (block 345 ?_) (block 346 ?_))) (mJoin (mJoin (block 347 ?_) (block 348 ?_)) (mJoin (block 349 ?_) (mJoin (block 350 ?_) (block 351 ?_)))))
              (mJoin (mJoin (mJoin (block 352 ?_) (block 353 ?_)) (mJoin (block 354 ?_) (block 355 ?_))) (mJoin (mJoin (block 356 ?_) (block 357 ?_)) (mJoin (block 358 ?_) (mJoin (block 359 ?_) (block 360 ?_))))))))
        (mJoin
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 361 ?_) (block 362 ?_)) (mJoin (block 363 ?_) (block 364 ?_))) (mJoin (mJoin (block 365 ?_) (block 366 ?_)) (mJoin (block 367 ?_) (mJoin (block 368 ?_) (block 369 ?_)))))
              (mJoin (mJoin (mJoin (block 370 ?_) (block 371 ?_)) (mJoin (block 372 ?_) (block 373 ?_))) (mJoin (mJoin (block 374 ?_) (block 375 ?_)) (mJoin (block 376 ?_) (mJoin (block 377 ?_) (block 378 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 379 ?_) (block 380 ?_)) (mJoin (block 381 ?_) (block 382 ?_))) (mJoin (mJoin (block 383 ?_) (block 384 ?_)) (mJoin (block 385 ?_) (mJoin (block 386 ?_) (block 387 ?_)))))
              (mJoin (mJoin (mJoin (block 388 ?_) (block 389 ?_)) (mJoin (block 390 ?_) (block 391 ?_))) (mJoin (mJoin (block 392 ?_) (block 393 ?_)) (mJoin (block 394 ?_) (mJoin (block 395 ?_) (block 396 ?_)))))))
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 397 ?_) (block 398 ?_)) (mJoin (block 399 ?_) (block 400 ?_))) (mJoin (mJoin (block 401 ?_) (block 402 ?_)) (mJoin (block 403 ?_) (mJoin (block 404 ?_) (block 405 ?_)))))
              (mJoin (mJoin (mJoin (block 406 ?_) (block 407 ?_)) (mJoin (block 408 ?_) (block 409 ?_))) (mJoin (mJoin (block 410 ?_) (block 411 ?_)) (mJoin (block 412 ?_) (mJoin (block 413 ?_) (block 414 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 415 ?_) (block 416 ?_)) (mJoin (block 417 ?_) (block 418 ?_))) (mJoin (mJoin (block 419 ?_) (block 420 ?_)) (mJoin (block 421 ?_) (mJoin (block 422 ?_) (block 423 ?_)))))
              (mJoin (mJoin (mJoin (block 424 ?_) (block 425 ?_)) (mJoin (block 426 ?_) (block 427 ?_))) (mJoin (mJoin (block 428 ?_) (block 429 ?_)) (mJoin (block 430 ?_) (mJoin (block 431 ?_) (block 432 ?_)))))))))
      (mJoin
        (mJoin
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 433 ?_) (block 434 ?_)) (mJoin (block 435 ?_) (block 436 ?_))) (mJoin (mJoin (block 437 ?_) (block 438 ?_)) (mJoin (block 439 ?_) (mJoin (block 440 ?_) (block 441 ?_)))))
              (mJoin (mJoin (mJoin (block 442 ?_) (block 443 ?_)) (mJoin (block 444 ?_) (block 445 ?_))) (mJoin (mJoin (block 446 ?_) (block 447 ?_)) (mJoin (block 448 ?_) (mJoin (block 449 ?_) (block 450 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 451 ?_) (block 452 ?_)) (mJoin (block 453 ?_) (block 454 ?_))) (mJoin (mJoin (block 455 ?_) (block 456 ?_)) (mJoin (block 457 ?_) (mJoin (block 458 ?_) (block 459 ?_)))))
              (mJoin (mJoin (mJoin (block 460 ?_) (block 461 ?_)) (mJoin (block 462 ?_) (block 463 ?_))) (mJoin (mJoin (block 464 ?_) (block 465 ?_)) (mJoin (block 466 ?_) (mJoin (block 467 ?_) (block 468 ?_)))))))
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 469 ?_) (block 470 ?_)) (mJoin (block 471 ?_) (block 472 ?_))) (mJoin (mJoin (block 473 ?_) (block 474 ?_)) (mJoin (block 475 ?_) (mJoin (block 476 ?_) (block 477 ?_)))))
              (mJoin (mJoin (mJoin (block 478 ?_) (block 479 ?_)) (mJoin (block 480 ?_) (block 481 ?_))) (mJoin (mJoin (block 482 ?_) (block 483 ?_)) (mJoin (block 484 ?_) (mJoin (block 485 ?_) (block 486 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 487 ?_) (block 488 ?_)) (mJoin (block 489 ?_) (block 490 ?_))) (mJoin (mJoin (block 491 ?_) (block 492 ?_)) (mJoin (block 493 ?_) (mJoin (block 494 ?_) (block 495 ?_)))))
              (mJoin (mJoin (mJoin (block 496 ?_) (block 497 ?_)) (mJoin (block 498 ?_) (block 499 ?_))) (mJoin (mJoin (block 500 ?_) (block 501 ?_)) (mJoin (block 502 ?_) (mJoin (block 503 ?_) (block 504 ?_))))))))
        (mJoin
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 505 ?_) (block 506 ?_)) (mJoin (block 507 ?_) (block 508 ?_))) (mJoin (mJoin (block 509 ?_) (block 510 ?_)) (mJoin (block 511 ?_) (mJoin (block 512 ?_) (block 513 ?_)))))
              (mJoin (mJoin (mJoin (block 514 ?_) (block 515 ?_)) (mJoin (block 516 ?_) (block 517 ?_))) (mJoin (mJoin (block 518 ?_) (block 519 ?_)) (mJoin (block 520 ?_) (mJoin (block 521 ?_) (block 522 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 523 ?_) (block 524 ?_)) (mJoin (block 525 ?_) (block 526 ?_))) (mJoin (mJoin (block 527 ?_) (block 528 ?_)) (mJoin (block 529 ?_) (mJoin (block 530 ?_) (block 531 ?_)))))
              (mJoin (mJoin (mJoin (block 532 ?_) (block 533 ?_)) (mJoin (block 534 ?_) (block 535 ?_))) (mJoin (mJoin (block 536 ?_) (block 537 ?_)) (mJoin (block 538 ?_) (mJoin (block 539 ?_) (block 540 ?_)))))))
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 541 ?_) (block 542 ?_)) (mJoin (block 543 ?_) (block 544 ?_))) (mJoin (mJoin (block 545 ?_) (block 546 ?_)) (mJoin (block 547 ?_) (mJoin (block 548 ?_) (block 549 ?_)))))
              (mJoin (mJoin (mJoin (block 550 ?_) (block 551 ?_)) (mJoin (block 552 ?_) (block 553 ?_))) (mJoin (mJoin (block 554 ?_) (block 555 ?_)) (mJoin (block 556 ?_) (mJoin (block 557 ?_) (block 558 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 559 ?_) (block 560 ?_)) (mJoin (block 561 ?_) (block 562 ?_))) (mJoin (mJoin (block 563 ?_) (block 564 ?_)) (mJoin (block 565 ?_) (mJoin (block 566 ?_) (block 567 ?_)))))
              (mJoin (mJoin (mJoin (block 568 ?_) (block 569 ?_)) (mJoin (block 570 ?_) (mJoin (block 571 ?_) (block 572 ?_)))) (mJoin (mJoin (block 573 ?_) (block 574 ?_)) (mJoin (block 575 ?_) (mJoin (block 576 ?_) (block 577 ?_)))))))))))
  (mJoin
    (mJoin
      (mJoin
        (mJoin
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 578 ?_) (block 579 ?_)) (mJoin (block 580 ?_) (block 581 ?_))) (mJoin (mJoin (block 582 ?_) (block 583 ?_)) (mJoin (block 584 ?_) (mJoin (block 585 ?_) (block 586 ?_)))))
              (mJoin (mJoin (mJoin (block 587 ?_) (block 588 ?_)) (mJoin (block 589 ?_) (block 590 ?_))) (mJoin (mJoin (block 591 ?_) (block 592 ?_)) (mJoin (block 593 ?_) (mJoin (block 594 ?_) (block 595 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 596 ?_) (block 597 ?_)) (mJoin (block 598 ?_) (block 599 ?_))) (mJoin (mJoin (block 600 ?_) (block 601 ?_)) (mJoin (block 602 ?_) (mJoin (block 603 ?_) (block 604 ?_)))))
              (mJoin (mJoin (mJoin (block 605 ?_) (block 606 ?_)) (mJoin (block 607 ?_) (block 608 ?_))) (mJoin (mJoin (block 609 ?_) (block 610 ?_)) (mJoin (block 611 ?_) (mJoin (block 612 ?_) (block 613 ?_)))))))
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 614 ?_) (block 615 ?_)) (mJoin (block 616 ?_) (block 617 ?_))) (mJoin (mJoin (block 618 ?_) (block 619 ?_)) (mJoin (block 620 ?_) (mJoin (block 621 ?_) (block 622 ?_)))))
              (mJoin (mJoin (mJoin (block 623 ?_) (block 624 ?_)) (mJoin (block 625 ?_) (block 626 ?_))) (mJoin (mJoin (block 627 ?_) (block 628 ?_)) (mJoin (block 629 ?_) (mJoin (block 630 ?_) (block 631 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 632 ?_) (block 633 ?_)) (mJoin (block 634 ?_) (block 635 ?_))) (mJoin (mJoin (block 636 ?_) (block 637 ?_)) (mJoin (block 638 ?_) (mJoin (block 639 ?_) (block 640 ?_)))))
              (mJoin (mJoin (mJoin (block 641 ?_) (block 642 ?_)) (mJoin (block 643 ?_) (block 644 ?_))) (mJoin (mJoin (block 645 ?_) (block 646 ?_)) (mJoin (block 647 ?_) (mJoin (block 648 ?_) (block 649 ?_))))))))
        (mJoin
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 650 ?_) (block 651 ?_)) (mJoin (block 652 ?_) (block 653 ?_))) (mJoin (mJoin (block 654 ?_) (block 655 ?_)) (mJoin (block 656 ?_) (mJoin (block 657 ?_) (block 658 ?_)))))
              (mJoin (mJoin (mJoin (block 659 ?_) (block 660 ?_)) (mJoin (block 661 ?_) (block 662 ?_))) (mJoin (mJoin (block 663 ?_) (block 664 ?_)) (mJoin (block 665 ?_) (mJoin (block 666 ?_) (block 667 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 668 ?_) (block 669 ?_)) (mJoin (block 670 ?_) (block 671 ?_))) (mJoin (mJoin (block 672 ?_) (block 673 ?_)) (mJoin (block 674 ?_) (mJoin (block 675 ?_) (block 676 ?_)))))
              (mJoin (mJoin (mJoin (block 677 ?_) (block 678 ?_)) (mJoin (block 679 ?_) (block 680 ?_))) (mJoin (mJoin (block 681 ?_) (block 682 ?_)) (mJoin (block 683 ?_) (mJoin (block 684 ?_) (block 685 ?_)))))))
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 686 ?_) (block 687 ?_)) (mJoin (block 688 ?_) (block 689 ?_))) (mJoin (mJoin (block 690 ?_) (block 691 ?_)) (mJoin (block 692 ?_) (mJoin (block 693 ?_) (block 694 ?_)))))
              (mJoin (mJoin (mJoin (block 695 ?_) (block 696 ?_)) (mJoin (block 697 ?_) (block 698 ?_))) (mJoin (mJoin (block 699 ?_) (block 700 ?_)) (mJoin (block 701 ?_) (mJoin (block 702 ?_) (block 703 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 704 ?_) (block 705 ?_)) (mJoin (block 706 ?_) (block 707 ?_))) (mJoin (mJoin (block 708 ?_) (block 709 ?_)) (mJoin (block 710 ?_) (mJoin (block 711 ?_) (block 712 ?_)))))
              (mJoin (mJoin (mJoin (block 713 ?_) (block 714 ?_)) (mJoin (block 715 ?_) (block 716 ?_))) (mJoin (mJoin (block 717 ?_) (block 718 ?_)) (mJoin (block 719 ?_) (mJoin (block 720 ?_) (block 721 ?_)))))))))
      (mJoin
        (mJoin
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 722 ?_) (block 723 ?_)) (mJoin (block 724 ?_) (block 725 ?_))) (mJoin (mJoin (block 726 ?_) (block 727 ?_)) (mJoin (block 728 ?_) (mJoin (block 729 ?_) (block 730 ?_)))))
              (mJoin (mJoin (mJoin (block 731 ?_) (block 732 ?_)) (mJoin (block 733 ?_) (block 734 ?_))) (mJoin (mJoin (block 735 ?_) (block 736 ?_)) (mJoin (block 737 ?_) (mJoin (block 738 ?_) (block 739 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 740 ?_) (block 741 ?_)) (mJoin (block 742 ?_) (block 743 ?_))) (mJoin (mJoin (block 744 ?_) (block 745 ?_)) (mJoin (block 746 ?_) (mJoin (block 747 ?_) (block 748 ?_)))))
              (mJoin (mJoin (mJoin (block 749 ?_) (block 750 ?_)) (mJoin (block 751 ?_) (block 752 ?_))) (mJoin (mJoin (block 753 ?_) (block 754 ?_)) (mJoin (block 755 ?_) (mJoin (block 756 ?_) (block 757 ?_)))))))
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 758 ?_) (block 759 ?_)) (mJoin (block 760 ?_) (block 761 ?_))) (mJoin (mJoin (block 762 ?_) (block 763 ?_)) (mJoin (block 764 ?_) (mJoin (block 765 ?_) (block 766 ?_)))))
              (mJoin (mJoin (mJoin (block 767 ?_) (block 768 ?_)) (mJoin (block 769 ?_) (block 770 ?_))) (mJoin (mJoin (block 771 ?_) (block 772 ?_)) (mJoin (block 773 ?_) (mJoin (block 774 ?_) (block 775 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 776 ?_) (block 777 ?_)) (mJoin (block 778 ?_) (block 779 ?_))) (mJoin (mJoin (block 780 ?_) (block 781 ?_)) (mJoin (block 782 ?_) (mJoin (block 783 ?_) (block 784 ?_)))))
              (mJoin (mJoin (mJoin (block 785 ?_) (block 786 ?_)) (mJoin (block 787 ?_) (block 788 ?_))) (mJoin (mJoin (block 789 ?_) (block 790 ?_)) (mJoin (block 791 ?_) (mJoin (block 792 ?_) (block 793 ?_))))))))
        (mJoin
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 794 ?_) (block 795 ?_)) (mJoin (block 796 ?_) (block 797 ?_))) (mJoin (mJoin (block 798 ?_) (block 799 ?_)) (mJoin (block 800 ?_) (mJoin (block 801 ?_) (block 802 ?_)))))
              (mJoin (mJoin (mJoin (block 803 ?_) (block 804 ?_)) (mJoin (block 805 ?_) (block 806 ?_))) (mJoin (mJoin (block 807 ?_) (block 808 ?_)) (mJoin (block 809 ?_) (mJoin (block 810 ?_) (block 811 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 812 ?_) (block 813 ?_)) (mJoin (block 814 ?_) (block 815 ?_))) (mJoin (mJoin (block 816 ?_) (block 817 ?_)) (mJoin (block 818 ?_) (mJoin (block 819 ?_) (block 820 ?_)))))
              (mJoin (mJoin (mJoin (block 821 ?_) (block 822 ?_)) (mJoin (block 823 ?_) (block 824 ?_))) (mJoin (mJoin (block 825 ?_) (block 826 ?_)) (mJoin (block 827 ?_) (mJoin (block 828 ?_) (block 829 ?_)))))))
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 830 ?_) (block 831 ?_)) (mJoin (block 832 ?_) (block 833 ?_))) (mJoin (mJoin (block 834 ?_) (block 835 ?_)) (mJoin (block 836 ?_) (mJoin (block 837 ?_) (block 838 ?_)))))
              (mJoin (mJoin (mJoin (block 839 ?_) (block 840 ?_)) (mJoin (block 841 ?_) (block 842 ?_))) (mJoin (mJoin (block 843 ?_) (block 844 ?_)) (mJoin (block 845 ?_) (mJoin (block 846 ?_) (block 847 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 848 ?_) (block 849 ?_)) (mJoin (block 850 ?_) (block 851 ?_))) (mJoin (mJoin (block 852 ?_) (block 853 ?_)) (mJoin (block 854 ?_) (mJoin (block 855 ?_) (block 856 ?_)))))
              (mJoin (mJoin (mJoin (block 857 ?_) (block 858 ?_)) (mJoin (block 859 ?_) (mJoin (block 860 ?_) (block 861 ?_)))) (mJoin (mJoin (block 862 ?_) (block 863 ?_)) (mJoin (block 864 ?_) (mJoin (block 865 ?_) (block 866 ?_))))))))))
    (mJoin
      (mJoin
        (mJoin
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 867 ?_) (block 868 ?_)) (mJoin (block 869 ?_) (block 870 ?_))) (mJoin (mJoin (block 871 ?_) (block 872 ?_)) (mJoin (block 873 ?_) (mJoin (block 874 ?_) (block 875 ?_)))))
              (mJoin (mJoin (mJoin (block 876 ?_) (block 877 ?_)) (mJoin (block 878 ?_) (block 879 ?_))) (mJoin (mJoin (block 880 ?_) (block 881 ?_)) (mJoin (block 882 ?_) (mJoin (block 883 ?_) (block 884 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 885 ?_) (block 886 ?_)) (mJoin (block 887 ?_) (block 888 ?_))) (mJoin (mJoin (block 889 ?_) (block 890 ?_)) (mJoin (block 891 ?_) (mJoin (block 892 ?_) (block 893 ?_)))))
              (mJoin (mJoin (mJoin (block 894 ?_) (block 895 ?_)) (mJoin (block 896 ?_) (block 897 ?_))) (mJoin (mJoin (block 898 ?_) (block 899 ?_)) (mJoin (block 900 ?_) (mJoin (block 901 ?_) (block 902 ?_)))))))
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 903 ?_) (block 904 ?_)) (mJoin (block 905 ?_) (block 906 ?_))) (mJoin (mJoin (block 907 ?_) (block 908 ?_)) (mJoin (block 909 ?_) (mJoin (block 910 ?_) (block 911 ?_)))))
              (mJoin (mJoin (mJoin (block 912 ?_) (block 913 ?_)) (mJoin (block 914 ?_) (block 915 ?_))) (mJoin (mJoin (block 916 ?_) (block 917 ?_)) (mJoin (block 918 ?_) (mJoin (block 919 ?_) (block 920 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 921 ?_) (block 922 ?_)) (mJoin (block 923 ?_) (block 924 ?_))) (mJoin (mJoin (block 925 ?_) (block 926 ?_)) (mJoin (block 927 ?_) (mJoin (block 928 ?_) (block 929 ?_)))))
              (mJoin (mJoin (mJoin (block 930 ?_) (block 931 ?_)) (mJoin (block 932 ?_) (block 933 ?_))) (mJoin (mJoin (block 934 ?_) (block 935 ?_)) (mJoin (block 936 ?_) (mJoin (block 937 ?_) (block 938 ?_))))))))
        (mJoin
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 939 ?_) (block 940 ?_)) (mJoin (block 941 ?_) (block 942 ?_))) (mJoin (mJoin (block 943 ?_) (block 944 ?_)) (mJoin (block 945 ?_) (mJoin (block 946 ?_) (block 947 ?_)))))
              (mJoin (mJoin (mJoin (block 948 ?_) (block 949 ?_)) (mJoin (block 950 ?_) (block 951 ?_))) (mJoin (mJoin (block 952 ?_) (block 953 ?_)) (mJoin (block 954 ?_) (mJoin (block 955 ?_) (block 956 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 957 ?_) (block 958 ?_)) (mJoin (block 959 ?_) (block 960 ?_))) (mJoin (mJoin (block 961 ?_) (block 962 ?_)) (mJoin (block 963 ?_) (mJoin (block 964 ?_) (block 965 ?_)))))
              (mJoin (mJoin (mJoin (block 966 ?_) (block 967 ?_)) (mJoin (block 968 ?_) (block 969 ?_))) (mJoin (mJoin (block 970 ?_) (block 971 ?_)) (mJoin (block 972 ?_) (mJoin (block 973 ?_) (block 974 ?_)))))))
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 975 ?_) (block 976 ?_)) (mJoin (block 977 ?_) (block 978 ?_))) (mJoin (mJoin (block 979 ?_) (block 980 ?_)) (mJoin (block 981 ?_) (mJoin (block 982 ?_) (block 983 ?_)))))
              (mJoin (mJoin (mJoin (block 984 ?_) (block 985 ?_)) (mJoin (block 986 ?_) (block 987 ?_))) (mJoin (mJoin (block 988 ?_) (block 989 ?_)) (mJoin (block 990 ?_) (mJoin (block 991 ?_) (block 992 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 993 ?_) (block 994 ?_)) (mJoin (block 995 ?_) (block 996 ?_))) (mJoin (mJoin (block 997 ?_) (block 998 ?_)) (mJoin (block 999 ?_) (mJoin (block 1000 ?_) (block 1001 ?_)))))
              (mJoin (mJoin (mJoin (block 1002 ?_) (block 1003 ?_)) (mJoin (block 1004 ?_) (block 1005 ?_))) (mJoin (mJoin (block 1006 ?_) (block 1007 ?_)) (mJoin (block 1008 ?_) (mJoin (block 1009 ?_) (block 1010 ?_)))))))))
      (mJoin
        (mJoin
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 1011 ?_) (block 1012 ?_)) (mJoin (block 1013 ?_) (block 1014 ?_))) (mJoin (mJoin (block 1015 ?_) (block 1016 ?_)) (mJoin (block 1017 ?_) (mJoin (block 1018 ?_) (block 1019 ?_)))))
              (mJoin (mJoin (mJoin (block 1020 ?_) (block 1021 ?_)) (mJoin (block 1022 ?_) (block 1023 ?_))) (mJoin (mJoin (block 1024 ?_) (block 1025 ?_)) (mJoin (block 1026 ?_) (mJoin (block 1027 ?_) (block 1028 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 1029 ?_) (block 1030 ?_)) (mJoin (block 1031 ?_) (block 1032 ?_))) (mJoin (mJoin (block 1033 ?_) (block 1034 ?_)) (mJoin (block 1035 ?_) (mJoin (block 1036 ?_) (block 1037 ?_)))))
              (mJoin (mJoin (mJoin (block 1038 ?_) (block 1039 ?_)) (mJoin (block 1040 ?_) (block 1041 ?_))) (mJoin (mJoin (block 1042 ?_) (block 1043 ?_)) (mJoin (block 1044 ?_) (mJoin (block 1045 ?_) (block 1046 ?_)))))))
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 1047 ?_) (block 1048 ?_)) (mJoin (block 1049 ?_) (block 1050 ?_))) (mJoin (mJoin (block 1051 ?_) (block 1052 ?_)) (mJoin (block 1053 ?_) (mJoin (block 1054 ?_) (block 1055 ?_)))))
              (mJoin (mJoin (mJoin (block 1056 ?_) (block 1057 ?_)) (mJoin (block 1058 ?_) (block 1059 ?_))) (mJoin (mJoin (block 1060 ?_) (block 1061 ?_)) (mJoin (block 1062 ?_) (mJoin (block 1063 ?_) (block 1064 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 1065 ?_) (block 1066 ?_)) (mJoin (block 1067 ?_) (block 1068 ?_))) (mJoin (mJoin (block 1069 ?_) (block 1070 ?_)) (mJoin (block 1071 ?_) (mJoin (block 1072 ?_) (block 1073 ?_)))))
              (mJoin (mJoin (mJoin (block 1074 ?_) (block 1075 ?_)) (mJoin (block 1076 ?_) (block 1077 ?_))) (mJoin (mJoin (block 1078 ?_) (block 1079 ?_)) (mJoin (block 1080 ?_) (mJoin (block 1081 ?_) (block 1082 ?_))))))))
        (mJoin
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 1083 ?_) (block 1084 ?_)) (mJoin (block 1085 ?_) (block 1086 ?_))) (mJoin (mJoin (block 1087 ?_) (block 1088 ?_)) (mJoin (block 1089 ?_) (mJoin (block 1090 ?_) (block 1091 ?_)))))
              (mJoin (mJoin (mJoin (block 1092 ?_) (block 1093 ?_)) (mJoin (block 1094 ?_) (block 1095 ?_))) (mJoin (mJoin (block 1096 ?_) (block 1097 ?_)) (mJoin (block 1098 ?_) (mJoin (block 1099 ?_) (block 1100 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 1101 ?_) (block 1102 ?_)) (mJoin (block 1103 ?_) (block 1104 ?_))) (mJoin (mJoin (block 1105 ?_) (block 1106 ?_)) (mJoin (block 1107 ?_) (mJoin (block 1108 ?_) (block 1109 ?_)))))
              (mJoin (mJoin (mJoin (block 1110 ?_) (block 1111 ?_)) (mJoin (block 1112 ?_) (block 1113 ?_))) (mJoin (mJoin (block 1114 ?_) (block 1115 ?_)) (mJoin (block 1116 ?_) (mJoin (block 1117 ?_) (block 1118 ?_)))))))
          (mJoin
            (mJoin
              (mJoin (mJoin (mJoin (block 1119 ?_) (block 1120 ?_)) (mJoin (block 1121 ?_) (block 1122 ?_))) (mJoin (mJoin (block 1123 ?_) (block 1124 ?_)) (mJoin (block 1125 ?_) (mJoin (block 1126 ?_) (block 1127 ?_)))))
              (mJoin (mJoin (mJoin (block 1128 ?_) (block 1129 ?_)) (mJoin (block 1130 ?_) (block 1131 ?_))) (mJoin (mJoin (block 1132 ?_) (block 1133 ?_)) (mJoin (block 1134 ?_) (mJoin (block 1135 ?_) (block 1136 ?_))))))
            (mJoin
              (mJoin (mJoin (mJoin (block 1137 ?_) (block 1138 ?_)) (mJoin (block 1139 ?_) (block 1140 ?_))) (mJoin (mJoin (block 1141 ?_) (block 1142 ?_)) (mJoin (block 1143 ?_) (mJoin (block 1144 ?_) (block 1145 ?_)))))
              (mJoin (mJoin (mJoin (block 1146 ?_) (block 1147 ?_)) (mJoin (block 1148 ?_) (mJoin (block 1149 ?_) (block 1150 ?_)))) (mJoin (mJoin (block 1151 ?_) (block 1152 ?_)) (mJoin (block 1153 ?_) (mJoin (block 1154 ?_) (block 1155 ?_))))))))))))
  all_goals decide +kernel

theorem middle {p : ℕ} (hp : p.Prime) (hl : 65536 < p) (hu : p < 1212153856) :
    aptGoal p :=
  mComplete (by decide) mQ_spec highOK mPreCheck mRowCheck mRangeOK (by decide) hp hl hu

end Brennan

end

theorem OMA.solution : type_of% @OMA.S_oeis_a359505.main := by
  exact Brennan.finish (fun _ hp hlo hu => Brennan.middle hp hlo hu)
