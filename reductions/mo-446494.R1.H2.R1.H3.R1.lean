import OMAReductions.R_mo_446494_R1_H2_R1
import Mathlib

/-!
# Equal-depth end points for four integer-valued cubes

Reduction of mo-446494.R1.H2.R1.H3 from #283317 (@TheBeems).
Credit: @NIGHTPURI. Both terminal obstructions H1 and H2 are open.
See also the Markoff moves in the discussion of #279766.

Write h(f) for the maximum of 0 and k*i - v₃([X^i]f) over nonzero
coefficients. For k = 0 this is the denominator depth. Start with the
trace s and the three Hadamard directions in decreasing order of h.

* `lift_divisor` recovers the fourth direction from pointwise divisibility.
* `weight_laws` and `pair_bounds` give h(u)+h(s)=h(v)+h(w) and h(v)>h(s).
  The identities hold at every integer weight with h(s)>0 and 3*h(s)>k.
* Write the excesses over h(s) as b+c, b, c. A Vieta move replaces
  b+c by b-c when c>0. It introduces powers of s in the denominators
  of the normalized coordinates. Discarding these would lose the
  polynomial and integer-value conditions.
* `descend` works with their polynomial numerators. At termination the
  excesses are g, g, 0 for g=gcd(b,c). After a nonempty descent the
  exponents of s downstairs are p, q, p+q with gcd(p,q)=1 and
  (p+q)*g=b+c for a descent starting from u/s, v/s, w/s.
  The numerators still take integer values. No power of their product
  is divisible by s, so the introduced denominators cannot all cancel.
-/

namespace OMA.R_mo_446494_R1_H2_R1_H3_R1
open Polynomial

/-! ## Heights and denominators -/

lemma has_weights (k : ℤ) : ∃ h : ℚ[X] → ℤ,
    (∀ f, 0 ≤ h f) ∧
    (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f) := by
  classical
  suffices ∀ f : ℚ[X], ∃ d : ℤ, 0 ≤ d ∧
      (∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ d) ∧
      (0 < d → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = d) by
    choose h hn hb hw using this
    exact ⟨h,hn,hb,hw⟩
  intro f
  let a (i : ℕ) := k*i - padicValRat 3 (f.coeff i)
  let A := insert (0:ℤ) (f.support.image a)
  obtain ⟨d,hd,top⟩ := Finset.exists_max_image A id
    (show A.Nonempty from ⟨0,Finset.mem_insert_self _ _⟩)
  refine ⟨d,top 0 (Finset.mem_insert_self _ _),?_,?_⟩
  · intro i hi
    exact top _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (mem_support_iff.mpr hi)))
  · intro h
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hd).resolve_left h.ne')
    exact ⟨i,mem_support_iff.mp hi,eq⟩

lemma weight_from_den (k : ℤ) (h : ℚ[X] → ℤ)
    (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
    (p : ℚ[X]) (i d : ℕ) (hd : 0 < d) (hdv : (3:ℕ)^d ∣ (p.coeff i).den) :
    p.coeff i ≠ 0 ∧ d + k*i ≤ h p := by
  have dv : 3 ∣ (p.coeff i).den := dvd_trans (dvd_pow_self _ hd.ne') hdv
  have ne : p.coeff i ≠ 0 := by
    intro z
    rw [z,Rat.den_zero] at dv
    norm_num at dv
  have nd : ¬ 3 ∣ (p.coeff i).num.natAbs := by
    intro hn
    have h3 := Nat.dvd_gcd hn dv
    rw [(p.coeff i).reduced.gcd_eq_one] at h3
    norm_num at h3
  have lower := (padicValNat_dvd_iff_le (p.coeff i).den_ne_zero).mp hdv
  have upper := hh.1 p i ne
  rw [padicValRat_def,padicValInt,padicValNat.eq_zero_of_not_dvd nd] at upper
  exact ⟨ne,by omega⟩

/-! ## Lifting integer specializations -/

/-- A common denominator for all values, with polynomial numerator. -/
lemma integer_scale (f : ℚ[X]) : ∃ (d : ℕ) (F : ℤ[X]), 0 < d ∧
    ∀ z : ℤ, ((F.eval z : ℤ) : ℚ) = (d:ℚ) * f.eval (z:ℚ) := by
  induction f using Polynomial.induction_on' with
  | monomial n a =>
    refine ⟨a.den,monomial n a.num,a.den_pos,fun z => ?_⟩
    rw [eval_monomial,eval_monomial,Int.cast_mul,Int.cast_pow,
      ← a.mul_den_eq_num]
    ring
  | add p q h g =>
    obtain ⟨d,F,hd,hF⟩ := h
    obtain ⟨e,G,he,hG⟩ := g
    refine ⟨d*e,C (e:ℤ)*F + C (d:ℤ)*G,Nat.mul_pos hd he,fun z => ?_⟩
    rw [eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_add]
    push_cast
    rw [hF,hG]
    ring

lemma avoiding_zeros (f : ℚ[X]) (hn : f ≠ 0) (z d : ℤ) (hd : d ≠ 0) :
    ∃ y : ℤ, d ∣ y-z ∧ f.eval (y:ℚ) ≠ 0 := by
  by_contra! h
  apply hn
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : Function.Injective (fun n : ℤ => ((z+d*n:ℤ):ℚ)) := by
    intro a b eq
    exact mul_left_cancel₀ hd (add_left_cancel (Int.cast_injective (α:=ℚ) eq))
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n,rfl⟩
  simp only [Set.mem_ofPred_eq,eval_zero]
  exact h _ (by simp)

lemma recover_integer (s w : ℚ[X]) (hs : s ≠ 0)
    (hr : ∀ y : ℤ, s.eval (y:ℚ) ≠ 0 → ∃ n : ℤ, w.eval (y:ℚ) = (n:ℚ)) :
    ∀ z : ℤ, ∃ n : ℤ, w.eval (z:ℚ) = (n:ℚ) := by
  obtain ⟨d,F,hd,hf⟩ := integer_scale w
  intro z
  obtain ⟨y,dy,ny⟩ := avoiding_zeros s hs z d (by omega)
  obtain ⟨m,hm⟩ := hr y ny
  have div : (d:ℤ) ∣ F.eval y := by
    refine ⟨m,?_⟩
    apply Int.cast_injective (α:=ℚ)
    rw [hf,hm,Int.cast_mul,Int.cast_natCast]
  obtain ⟨n,hn⟩ := (dvd_sub_right div).mp (dvd_trans dy (sub_dvd_eval_sub y z F))
  refine ⟨n,?_⟩
  apply mul_left_cancel₀ (show (d:ℚ) ≠ 0 by exact_mod_cast hd.ne')
  rw [← hf,hn,Int.cast_mul,Int.cast_natCast]

/-- A polynomial times an integer linear combination of two fixed polynomials
is one at every integer outside the zeros of g. Its scaled values then lie
among the divisors of one fixed nonzero integer. -/
lemma bounded_divisor (g p a b : ℚ[X]) (hg : g ≠ 0)
    (h : ∀ z : ℤ, g.eval (z:ℚ) ≠ 0 → ∃ n : ℤ,
      p.eval (z:ℚ) * (a.eval (z:ℚ) + (n:ℚ)*b.eval (z:ℚ)) = 1) :
    ∃ c : ℚ, p = C c := by
  obtain ⟨d,F,hd,hF⟩ := integer_scale p
  obtain ⟨e,A,he,hA⟩ := integer_scale a
  obtain ⟨f,B,hf,hB⟩ := integer_scale b
  let D := (d:ℤ)*e*f
  have hD : 0 < D := by unfold D; exact_mod_cast (Nat.mul_pos (Nat.mul_pos hd he) hf)
  have div (z : ℤ) (hz : g.eval (z:ℚ) ≠ 0) : F.eval z ∣ D := by
    obtain ⟨n,hn⟩ := h z hz
    refine ⟨(f:ℤ) * A.eval z + (e:ℤ) * n * B.eval z,?_⟩
    apply Int.cast_injective (α:=ℚ)
    unfold D
    push_cast
    rw [hF,hA,hB]
    linear_combination -(d:ℚ)*e*f*hn
  let I := Finset.Icc (-D) D
  have eq : g * (∏ i ∈ I, (p - C ((i:ℚ)/d))) = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Int.cast_injective (α:=ℚ))).mono
    rintro _ ⟨z,rfl⟩
    simp only [Set.mem_ofPred_eq,eval_zero,eval_mul,eval_prod]
    by_cases hz : g.eval (z:ℚ) = 0
    · exact mul_eq_zero_of_left hz _
    · apply mul_eq_zero_of_right
      have le := div z hz
      have mem : F.eval z ∈ I := Finset.mem_Icc.mpr
        ⟨neg_le.mp (Int.le_of_dvd hD (neg_dvd.mpr le)),Int.le_of_dvd hD le⟩
      apply Finset.prod_eq_zero mem
      rw [eval_sub,eval_C,hF,mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne'),sub_self]
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_left hg)
  exact ⟨_,sub_eq_zero.mp hi⟩

/-- Lift divisibility of all the specializations to divisibility in ℚ[X],
including integer values of the quotient at any exceptional points. -/
lemma lift_divisor (s r : ℚ[X]) (hs : s ≠ 0)
    (hr : ∀ y : ℤ, ∃ n : ℤ, r.eval (y:ℚ) = s.eval (y:ℚ) * (n:ℚ)) :
    ∃ w : ℚ[X], r = s*w ∧ (∀ y : ℤ, ∃ n : ℤ, w.eval (y:ℚ) = (n:ℚ)) := by
  classical
  let g := EuclideanDomain.gcd s r
  let a := EuclideanDomain.gcdA s r
  let b := EuclideanDomain.gcdB s r
  have eg : g = s*a + r*b := EuclideanDomain.gcd_eq_gcd_ab s r
  obtain ⟨p,hp⟩ : g ∣ s := EuclideanDomain.gcd_dvd_left s r
  obtain ⟨q,hq⟩ : g ∣ r := EuclideanDomain.gcd_dvd_right s r
  have hg : g ≠ 0 := fun z => hs (by rw [hp,z,zero_mul])
  obtain ⟨c,ec⟩ : ∃ c : ℚ, p = C c := by
    apply bounded_divisor g p a b hg
    intro z hz
    obtain ⟨n,hn⟩ := hr z
    refine ⟨n,?_⟩
    apply mul_left_cancel₀ hz
    have h := congrArg (eval (z:ℚ)) eg
    rw [eval_add,eval_mul,eval_mul,hn,hp,eval_mul] at h
    linear_combination -h
  have nc : c ≠ 0 := fun z => hs (by rw [hp,ec,z,map_zero,mul_zero])
  have eq : r = s * (C c⁻¹ * q) := by
    rw [hp,ec,mul_assoc,← mul_assoc (C c),← map_mul,mul_inv_cancel₀ nc,map_one,one_mul,hq]
  refine ⟨_,eq,recover_integer s _ hs ?_⟩
  intro y hy
  obtain ⟨n,hn⟩ := hr y
  rw [eq,eval_mul] at hn
  exact ⟨n,mul_left_cancel₀ hy hn⟩

/-! ## Control of denominators under a Vieta move -/

lemma prod_dvd {s a b : ℚ[X]} (hd : s ∣ a-b) (n : ℕ) (ht : s ∣ b^n) : s ∣ a^n := by
  have hm := dvd_trans hd (sub_dvd_pow_sub_pow a b n)
  exact (dvd_sub_left ht).mp hm

lemma initial_poles (s u v w : ℚ[X]) (P Q : ℤ)
    (hn : ∀ n : ℕ, ¬ s ∣ (16*(C (P:ℚ)*X+C (Q:ℚ)))^n)
    (eq : s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w = 16 * (C (P:ℚ) * X + C (Q:ℚ))) :
    ∀ n : ℕ, ¬ s ∣ (u*v*w)^n := by
  intro n dv
  have hd : s ∣ 16*(C (P:ℚ)*X+C (Q:ℚ)) - 6*(u*v*w) := by
    refine ⟨s^2+3*(u^2+v^2+w^2),?_⟩
    rw [← eq]
    ring
  apply hn n
  apply prod_dvd hd n
  rw [mul_pow]
  exact dvd_mul_of_dvd_right dv _

lemma retained_poles (s u v w : ℚ[X]) (d : ℕ) (hd : 0 < d)
    (hn : ∀ n : ℕ, ¬ s ∣ (u*v*w)^n) :
    ∀ n : ℕ, ¬ s ∣ ((-(s^d*u+2*v*w))*v*w)^n := by
  intro n dv
  have same : s ∣ (-2)*(v*w)^2 - (-(s^d*u+2*v*w))*v*w := by
    rw [show (-2)*(v*w)^2 - (-(s^d*u+2*v*w))*v*w = s^d*(u*v*w) by ring]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ hd.ne') _
  have db := prod_dvd same n dv
  rw [mul_pow,← pow_mul] at db
  have nc : (-2:ℚ) ≠ 0 := by norm_num
  have z : (C ((-2:ℚ)⁻¹))^n * (-2:ℚ[X])^n = 1 := by
    rw [← mul_pow, ← C_ofNat (R:=ℚ) (n:=2), ← map_neg,
      ← map_mul,inv_mul_cancel₀ nc,map_one,one_pow]
  have dd := dvd_mul_of_dvd_right db ((C ((-2:ℚ)⁻¹))^n)
  rw [← mul_assoc,z,one_mul] at dd
  apply hn (2*n)
  rw [mul_assoc u,mul_pow]
  exact dvd_mul_of_dvd_right dd _

lemma retained_values (s u v w : ℚ[X]) (d : ℕ)
    (sv : ∀ z : ℤ, ∃ i : ℤ, s.eval (z:ℚ) = (i:ℚ))
    (uv : ∀ z : ℤ, ∃ i : ℤ, u.eval (z:ℚ) = (i:ℚ))
    (vv : ∀ z : ℤ, ∃ i : ℤ, v.eval (z:ℚ) = (i:ℚ))
    (wv : ∀ z : ℤ, ∃ i : ℤ, w.eval (z:ℚ) = (i:ℚ)) :
    ∀ z : ℤ, ∃ i : ℤ, (-(s^d*u+2*v*w)).eval (z:ℚ) = (i:ℚ) := by
  intro z
  obtain ⟨a,ha⟩ := sv z
  obtain ⟨b,hb⟩ := uv z
  obtain ⟨c,hc⟩ := vv z
  obtain ⟨e,he⟩ := wv z
  refine ⟨-(a^d*b+2*c*e),?_⟩
  simp [ha,hb,hc,he]

lemma raw_move (s u v w : ℚ[X]) (d p q r : ℕ)
    (hp : p ≤ d) (hq : q ≤ d) (hr : r ≤ d) (lt : p < q+r) :
    -(s^d*(s^(d-p)*u)+2*(s^(d-q)*v)*(s^(d-r)*w)) =
      s^(2*d-(q+r)) * (-(s^(q+r-p)*u+2*v*w)) := by
  have x : s^d*s^(d-p) = s^(2*d-(q+r))*s^(q+r-p) := by
    rw [← pow_add,← pow_add,show d+(d-p) = 2*d-(q+r)+(q+r-p) by omega]
  have y : s^(d-q)*s^(d-r) = s^(2*d-(q+r)) := by
    rw [← pow_add,show d-q+(d-r) = 2*d-(q+r) by omega]
  linear_combination -u*x - 2*v*w*y

/-! ## Integer weights and reduction modulo 3 -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma weight_laws :
    let form (s u v w : ℚ[X]) := s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w
    (∀ (k : ℤ) (h : ℚ[X] → ℤ)
    (_hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
    (s u v w : ℚ[X]) (P Q : ℤ)
    (_hs : 0 < h s) (_hk : k < 3*h s) (_hu : h v ≤ h u) (_hv : h w ≤ h v)
    (_eq : s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w = 16 * (C (P:ℚ) * X + C (Q:ℚ))),
      h s < h v ∧ h s ≤ h w ∧ h s + h u = h v + h w) ∧
    (∀ (k : ℤ) (h : ℚ[X] → ℤ)
    (_hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
    (s u : ℚ[X]) (_hs : 0 < h s) (_hu : h s < h u),
      h (s+u) = h u ∧ h (s-u) = h u) ∧
    (∀ (k : ℤ) (h : ℚ[X] → ℤ)
    (_hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
    (s u : ℚ[X]) (_hs : 0 < h s) (_hu : h s ≤ h u),
      h (s+u) = h u ∨ h (s-u) = h u) ∧
    (∀ (h : ℚ[X] → ℤ)
    (_hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → 0*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ 0*i - padicValRat 3 (f.coeff i) = h f)) (_hn : ∀ f, 0 ≤ h f)
    (s : ℚ[X]) (_hs : 0 < h s) (_Sval : ∀ y : ℤ, ∃ j : ℤ, s.eval (y:ℚ) = (j:ℚ))
    (P Q : ℤ) (_hp : ¬(3:ℤ) ∣ P) (n : ℕ),
      ¬ s ∣ (16*(C (P:ℚ)*X+C (Q:ℚ)))^n) ∧
    (∀ (k : ℤ) (h : ℚ[X] → ℤ)
    (_hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
    (s u v w : ℚ[X]) (P Q : ℤ) (d p q r : ℕ)
    (_hd : 0 < d) (_hp : p ≤ d) (_hq : q ≤ d) (_hr : r ≤ d) (_lt : p < q+r)
    (b c : ℕ) (_hc : 0 < c) (_hbc : c ≤ b)
    (_hs : 0 < h s) (_hk : k < 3*h s)
    (_hu : h u = p*h s + (b:ℤ) + c) (_hv : h v = q*h s + b)
    (_hw : h w = r*h s + c)
    (_eq : form (s^d) (s^(d-p)*u) (s^(d-q)*v) (s^(d-r)*w) = (s^(d-1))^3 * (16*(C (P:ℚ)*X+C (Q:ℚ)))),
      h (-(s^(q+r-p)*u+2*v*w)) = ((q+r:ℕ):ℤ)*h s + ((b-c:ℕ):ℤ)) := by
  intro form

  -- Represent a 3-integral rational with a denominator prime to 3.
  let residue (x : ℚ) (r : (ZMod 3)) : Prop :=
    ∃ a b : ℤ, (b : (ZMod 3)) ≠ 0 ∧ x * (b : ℚ) = (a : ℚ) ∧ r * (b : (ZMod 3)) = (a : (ZMod 3))
  have res_ofInt (a : ℤ) : residue a a :=
    ⟨a,1,by simp,by simp,by simp⟩
  have res_zero : residue 0 0 := by simpa using res_ofInt 0
  have res_atZero {r : (ZMod 3)} (h : residue 0 r) : r = 0 := by
    obtain ⟨a,b,hb,ha,hr⟩ := h
    have : a = 0 := by exact_mod_cast (show (a:ℚ) = 0 by rw [← ha, zero_mul])
    rw [this,Int.cast_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_right hb
  have res_add {x y : ℚ} {r s : (ZMod 3)} (h : residue x r) (j : residue y s) : residue (x+y) (r+s) := by
    obtain ⟨a,b,hb,ha,hr⟩ := h
    obtain ⟨c,d,hd,hc,hs⟩ := j
    refine ⟨a*d+c*b,b*d,?_,?_,?_⟩
    · rw [Int.cast_mul]
      exact mul_ne_zero hb hd
    · push_cast
      rw [← ha,← hc]
      ring
    · push_cast
      rw [← hr,← hs]
      ring
  have res_mul {x y : ℚ} {r s : (ZMod 3)} (h : residue x r) (j : residue y s) : residue (x*y) (r*s) := by
    obtain ⟨a,b,hb,ha,hr⟩ := h
    obtain ⟨c,d,hd,hc,hs⟩ := j
    refine ⟨a*c,b*d,?_,?_,?_⟩
    · rw [Int.cast_mul]
      exact mul_ne_zero hb hd
    · rw [Int.cast_mul,Int.cast_mul,← ha,← hc]
      ring
    · rw [Int.cast_mul,Int.cast_mul,← hr,← hs]
      ring
  have res_neg {x : ℚ} {r : (ZMod 3)} (h : residue x r) : residue (-x) (-r) := by
    simpa using res_mul (res_ofInt (-1)) h
  have res_power {k : ℤ} (hk : 0 < k) : residue ((3:ℚ)^k) 0 := by
    lift k to ℕ using hk.le with n
    have hn : n ≠ 0 := by omega
    have z : (3:(ZMod 3)) = 0 := by decide
    simpa [z,zero_pow hn] using res_ofInt ((3:ℤ)^n)
  have integerUnit (z : ℤ) (hn : z ≠ 0) :
      ∃ a : ℤ, (a:(ZMod 3)) ≠ 0 ∧ z = (3:ℤ)^(padicValNat 3 z.natAbs)*a := by
    have hd := (Int.natCast_dvd (n:=z)).mpr (pow_padicValNat_dvd (p:=3))
    push_cast at hd
    obtain ⟨a,ha⟩ := hd
    refine ⟨a,?_,ha⟩
    intro h
    have h3 : (3:ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h
    apply pow_succ_padicValNat_not_dvd (p:=3) (n:=z.natAbs) (by simpa)
    apply (Int.natCast_dvd (n:=z)).mp
    push_cast
    rw [pow_succ]
    exact dvd_trans (mul_dvd_mul_left _ h3) (dvd_of_eq ha.symm)
  have rationalUnit {x : ℚ} (hx : x ≠ 0) :
      ∃ u : ℚ, ∃ v : (ZMod 3), v ≠ 0 ∧ residue u v ∧ x = 3^(padicValRat 3 x)*u := by
    obtain ⟨a,ha,ea⟩ := integerUnit x.num (by simpa)
    obtain ⟨b,hb,eb⟩ := integerUnit x.den (by exact_mod_cast x.den_ne_zero)
    rw [Int.natAbs_natCast] at eb
    have nb : (b:ℚ) ≠ 0 := by
      have h : b ≠ 0 := by intro e; rw [e,Int.cast_zero] at hb; contradiction
      exact_mod_cast h
    refine ⟨(a:ℚ)/b,(a:(ZMod 3))/b,div_ne_zero ha hb,⟨a,b,hb,div_mul_cancel₀ _ nb,div_mul_cancel₀ _ hb⟩,?_⟩
    have en := congrArg (Int.cast (R:=ℚ)) ea
    have ed := congrArg (Int.cast (R:=ℚ)) eb
    push_cast at en ed
    rw [padicValRat_def,padicValInt,zpow_sub₀ (by norm_num : (3:ℚ) ≠ 0),
      zpow_natCast,zpow_natCast]
    calc
      x = (x.num:ℚ)/x.den := x.num_div_den.symm
      _ = _ := by rw [en,ed]; ring

  -- Coefficientwise initial forms, including zero for a strict bound.
  let gr (k d : ℤ) (f : ℚ[X]) (F : (ZMod 3)[X]) : Prop :=
    ∀ i : ℕ, residue ((3:ℚ) ^ (d - k*i) * f.coeff i) (F.coeff i)
  have gr_atZero {k d : ℤ} {F : (ZMod 3)[X]} (h : gr k d 0 F) : F = 0 := by
    ext i
    have hi := h i
    rw [coeff_zero,mul_zero] at hi
    rw [coeff_zero,res_atZero hi]
  have gr_add {k d : ℤ} {f g : ℚ[X]} {F G : (ZMod 3)[X]}
      (hf : gr k d f F) (hg : gr k d g G) : gr k d (f+g) (F+G) := by
    intro i
    rw [coeff_add,coeff_add,mul_add]
    exact res_add (hf i) (hg i)
  have gr_neg {k d : ℤ} {f : ℚ[X]} {F : (ZMod 3)[X]}
      (hf : gr k d f F) : gr k d (-f) (-F) := by
    intro i
    rw [coeff_neg,coeff_neg,mul_neg]
    exact res_neg (hf i)
  have gr_unique {k d : ℤ} {f : ℚ[X]} {F G : (ZMod 3)[X]}
      (hf : gr k d f F) (hg : gr k d f G) : F = G := by
    have t := gr_add hf (gr_neg hg)
    rw [add_neg_cancel] at t
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using gr_atZero t)
  have gr_lower {k d e : ℤ} {f : ℚ[X]} {F : (ZMod 3)[X]} (hf : gr k d f F)
      (h : d < e) : gr k e f 0 := by
    intro i
    rw [coeff_zero, show e-k*i = (e-d)+(d-k*i) by omega,
        zpow_add₀ (by norm_num : (3:ℚ) ≠ 0),mul_assoc]
    simpa only [zero_mul] using res_mul (res_power (sub_pos.mpr h)) (hf i)
  have res_sum {α : Type} (A : Finset α) (u : α → ℚ) (v : α → (ZMod 3))
      (H : ∀ i ∈ A, residue (u i) (v i)) :
      residue (∑ i ∈ A, u i) (∑ i ∈ A, v i) := by
    classical
    induction A using Finset.induction_on with
    | empty => simpa using res_zero
    | @insert i A hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact res_add (H i (by simp)) (ih (fun j hj => H j (by simp [hj])))
  have gr_mul {k d e : ℤ} {f g : ℚ[X]} {F G : (ZMod 3)[X]}
      (hf : gr k d f F) (hg : gr k e g G) : gr k (d+e) (f*g) (F*G) := by
    intro i
    rw [coeff_mul,coeff_mul,Finset.mul_sum]
    apply res_sum
    rintro ⟨a,b⟩ hij
    have hij' : a+b=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    subst i
    dsimp
    rw [show d+e-k*((a:ℤ)+b) = (d-k*a)+(e-k*b) by ring,
        zpow_add₀ (by norm_num : (3:ℚ) ≠ 0),mul_mul_mul_comm]
    exact res_mul (hf a) (hg b)
  have gr_int (k a : ℤ) : gr k 0 (C (a:ℚ)) (C (a:(ZMod 3))) := by
    intro i
    rw [coeff_C,coeff_C]
    split
    · subst i
      simpa using res_ofInt a
    · rw [mul_zero]
      exact res_zero
  have gr_three (k : ℤ) : gr k (-1) 3 1 := by
    intro i
    rw [← C_ofNat (R := ℚ) (n := 3),coeff_C,coeff_one]
    split
    · subst i
      simpa using res_ofInt 1
    · rw [mul_zero]
      exact res_zero
  have gr_var (k : ℤ) : gr k k X X := by
    intro i
    rw [coeff_X,coeff_X]
    split
    · subst i
      simpa using res_ofInt 1
    · rw [mul_zero]
      exact res_zero

  -- Realize the initial form at the upper bound on the support.
  have gr_top (k : ℤ) (h : ℚ[X] → ℤ)
      (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
      (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
      (f : ℚ[X]) :
      ∃ F, gr k (h f) f F ∧ (0 < h f → F ≠ 0) := by
    classical
    have aux (i : ℕ) : ∃ r, residue ((3:ℚ) ^ (h f - k*i) * f.coeff i) r ∧
        (f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) = h f → r ≠ 0) := by
      by_cases hz : f.coeff i = 0
      · exact ⟨0,by rw [hz,mul_zero]; exact res_zero,fun hn _ => (hn hz).elim⟩
      obtain ⟨a,b,nb,hb,eq⟩ := rationalUnit hz
      have le := hh.1 f i hz
      have rew : (3:ℚ) ^ (h f - k*i) * f.coeff i =
          3 ^ (h f - k*i + padicValRat 3 (f.coeff i)) * a := by
        rw [zpow_add₀ (by norm_num : (3:ℚ) ≠ 0),mul_assoc,← eq]
      by_cases ht : k*i - padicValRat 3 (f.coeff i) = h f
      · refine ⟨b,?_,fun _ _ => nb⟩
        rw [rew, show h f - k*i + padicValRat 3 (f.coeff i) = 0 by omega, zpow_zero,one_mul]
        exact hb
      · refine ⟨0,?_,fun _ q => (ht q).elim⟩
        rw [rew]
        simpa only [zero_mul] using res_mul
          (res_power (show 0 < h f - k*i + padicValRat 3 (f.coeff i) by omega)) hb
    choose r hr nr using aux
    let F := ∑ i ∈ f.support, monomial i (r i)
    have val (i : ℕ) (hi : f.coeff i ≠ 0) : F.coeff i = r i := by
      simp [F,finsetSum_coeff,coeff_monomial,hi]
    refine ⟨F,?_,?_⟩
    · intro i
      by_cases hz : f.coeff i = 0
      · simpa [F,finsetSum_coeff,coeff_monomial,hz] using res_zero
      · rw [val i hz]
        exact hr i
    · intro hp zf
      obtain ⟨i,hi,eq⟩ := hh.2 f hp
      apply nr i hi eq
      rw [← val i hi,zf,coeff_zero]
  have gr_sq {k d : ℤ} {f : ℚ[X]} {F : (ZMod 3)[X]}
      (hf : gr k d f F) : gr k (2*d) (f^2) (F^2) := by
    simpa only [pow_two,two_mul] using gr_mul hf hf
  have gr_cube {k d : ℤ} {f : ℚ[X]} {F : (ZMod 3)[X]}
      (hf : gr k d f F) : gr k (3*d) (f^3) (F^3) := by
    rw [show 3*d=2*d+d by omega,pow_succ,pow_succ]
    exact gr_mul (gr_sq hf) hf
  have gr_pair {U V : (ZMod 3)[X]} (hu : U ≠ 0) : U^2 + V^2 ≠ 0 := by
    intro eq
    have e := congrArg leadingCoeff (eq_neg_of_add_eq_zero_left eq)
    rw [leadingCoeff_pow,leadingCoeff_neg,leadingCoeff_pow] at e
    have h : ∀ u v : (ZMod 3), u^2 = -(v^2) → u = 0 := by decide
    exact hu (leadingCoeff_eq_zero.mp (h _ _ e))
  have gr_mute {k d : ℤ} (P Q : ℤ) (h0 : 0 < d) (hk : k < d) :
      gr k d (16 * (C (P:ℚ) * X + C (Q:ℚ))) 0 := by
    have t := gr_lower (gr_mul (gr_int k P) (gr_var k)) (show 0+k < d by omega)
    have c := gr_lower (gr_int k Q) h0
    have m := gr_mul (gr_int k 16) (gr_add t c)
    simpa only [zero_add,Int.cast_ofNat,C_ofNat,mul_zero] using m
  have gr_six {k : ℤ} : gr k (-1) 6 2 := by
    have t := gr_mul (gr_three k) (gr_int k 2)
    simp only [Int.cast_ofNat, C_ofNat, one_mul,add_zero] at t
    norm_num at t
    exact t
  have gr_square_sum {k a b c : ℤ} {u v w : ℚ[X]} {U V W : (ZMod 3)[X]}
      (gu : gr k a u U) (gv : gr k b v V) (gw : gr k c w W)
      (hab : b ≤ a) (hbc : c ≤ b) :
      ∃ Z, gr k (2*a) (u^2+v^2+w^2) Z ∧ (U ≠ 0 → c < a → Z ≠ 0) := by
    rcases hab.eq_or_lt with rfl|hlt
    · have m := gr_add (gr_sq gu) (gr_sq gv)
      rcases hbc.eq_or_lt with rfl|h
      · exact ⟨_,gr_add m (gr_sq gw),fun _ ht => (lt_irrefl _ ht).elim⟩
      · refine ⟨_,gr_add m (gr_lower (gr_sq gw) (by omega)),fun hn _ => ?_⟩
        rw [add_zero]
        exact gr_pair hn
    · refine ⟨_,gr_add (gr_add (gr_sq gu) (gr_lower (gr_sq gv) (by omega)))
        (gr_lower (gr_sq gw) (by omega)),fun hn _ => ?_⟩
      rw [add_zero,add_zero]
      exact pow_ne_zero _ hn

  -- Compare the trace cube, the signed squares, and the product.
  have height_balance (k : ℤ) (h : ℚ[X] → ℤ)
      (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
      (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
      (s u v w : ℚ[X]) (P Q : ℤ)
      (hs : 0 < h s) (hk : k < 3*h s) (hu : h v ≤ h u) (hv : h w ≤ h v)
      (eq : s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w = 16 * (C (P:ℚ) * X + C (Q:ℚ))) :
      h s < h v ∧ h s ≤ h w ∧ h s + h u = h v + h w := by
    obtain ⟨S,gs,ns⟩ := gr_top k h hh s
    obtain ⟨U,gu,nu⟩ := gr_top k h hh u
    obtain ⟨V,gv,nv⟩ := gr_top k h hh v
    obtain ⟨W,gw,nw⟩ := gr_top k h hh w
    obtain ⟨Z,gz,nz⟩ := gr_square_sum gu gv gw hu hv
    have gt := gr_cube gs
    have gq := gr_mul (gr_mul (gr_three k) gs) gz
    have gp := gr_mul (gr_mul (gr_mul gr_six gu) gv) gw
    have big : h s < h u := by
      by_contra! e
      have r := gr_add (gr_add gt (gr_lower gq (by omega))) (gr_lower gp (by omega))
      rw [eq,add_zero,add_zero] at r
      exact pow_ne_zero 3 (ns hs) (gr_unique r (gr_mute P Q (by omega) hk))
    have dom : 3*h s < -1+h s+2*h u := by omega
    have g := gr_add (gr_lower gt dom) gq
    rw [one_mul,zero_add] at g
    rcases lt_trichotomy (-1+h s+2*h u) (-1+h u+h v+h w) with lo | same | hi
    · have t := gr_add (gr_lower g lo) gp
      rw [eq,zero_add] at t
      have bad := gr_unique t (gr_mute P Q (by omega) (by omega))
      have two : (2:(ZMod 3)[X]) ≠ 0 := by
        rw [← C_ofNat (R:=(ZMod 3)) (n:=2)]
        exact C_ne_zero.mpr (by decide)
      exact False.elim (mul_ne_zero (mul_ne_zero (mul_ne_zero two (nu (by omega)))
        (nv (by omega))) (nw (by omega)) bad)
    · omega
    · have t := gr_add g (gr_lower gp hi)
      rw [eq,add_zero] at t
      have bad := gr_unique t (gr_mute P Q (by omega) (by omega))
      exact False.elim (mul_ne_zero (ns hs) (nz (nu (by omega)) (by omega)) bad)
  have gr_exact {k d : ℤ} {p : ℚ[X]} {P : (ZMod 3)[X]} (hd : 0 < d) (gp : gr k d p P)
      (np : P ≠ 0) (h : ℚ[X] → ℤ)
      (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
      (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f)) :
      h p = d := by
    obtain ⟨Q,gq,nq⟩ := gr_top k h hh p
    rcases lt_trichotomy (h p) d with low|same|high
    · exact False.elim (np (gr_unique gp (gr_lower gq low)))
    · exact same
    · exact False.elim (nq (hd.trans high) (gr_unique gq (gr_lower gp high)))
  have gr_two : (2:(ZMod 3)[X]) ≠ 0 := by
    rw [← C_ofNat (R:=(ZMod 3)) (n:=2)]
    exact C_ne_zero.mpr (by decide)
  have gr_three_sq {k a b : ℤ} {u v : ℚ[X]} {U V : (ZMod 3)[X]}
      (gu : gr k a u U) (gv : gr k b v V) (nu : U ≠ 0)
      (h : b ≤ a) :
      ∃ Z, gr k (2*a) (u^2+v^2) Z ∧ Z ≠ 0 := by
    rcases h.eq_or_lt with rfl|hlt
    · exact ⟨_,gr_add (gr_sq gu) (gr_sq gv),gr_pair nu⟩
    · refine ⟨_,gr_add (gr_sq gu) (gr_lower (gr_sq gv) (by omega)),?_⟩
      rw [add_zero]
      exact pow_ne_zero _ nu
  have gr_offset {k a b : ℤ} {u v : ℚ[X]} {U V : (ZMod 3)[X]}
      (gu : gr k a u U) (gv : gr k b v V) (h : b < a) :
      gr k a (v+u) U ∧ gr k a (v-u) (-U) := by
    constructor
    · simpa only [zero_add] using gr_add (gr_lower gv h) gu
    · simpa only [sub_eq_add_neg,zero_add] using gr_add (gr_lower gv h) (gr_neg gu)
  have gr_both {k a b : ℤ} {u v : ℚ[X]} {U V : (ZMod 3)[X]}
      (gu : gr k a u U) (gv : gr k b v V) (nu : U ≠ 0) (h : b ≤ a) :
      (∃ W, gr k a (v+u) W ∧ W ≠ 0) ∨ (∃ W, gr k a (v-u) W ∧ W ≠ 0) := by
    rcases h.eq_or_lt with rfl|hlt
    · by_cases c : V+U = 0
      · have hm : gr k b (v-u) (V-U) := by
          simpa only [sub_eq_add_neg] using gr_add gv (gr_neg gu)
        refine Or.inr ⟨_,hm,?_⟩
        intro bad
        apply mul_ne_zero gr_two nu
        linear_combination c - bad
      · exact Or.inl ⟨_,gr_add gv gu,c⟩
    · exact Or.inl ⟨_,(gr_offset gu gv hlt).1,nu⟩
  have weights_offset (k : ℤ) (h : ℚ[X] → ℤ)
      (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
      (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
      (s u : ℚ[X]) (hs : 0 < h s) (hu : h s < h u) :
      h (s+u) = h u ∧ h (s-u) = h u := by
    obtain ⟨S,gs,_⟩ := gr_top k h hh s
    obtain ⟨U,gu,nu⟩ := gr_top k h hh u
    have pos := hs.trans hu
    have t := gr_offset gu gs hu
    exact ⟨gr_exact pos t.1 (nu pos) h hh,gr_exact pos t.2 (neg_ne_zero.mpr (nu pos)) h hh⟩
  have weights_both (k : ℤ) (h : ℚ[X] → ℤ)
      (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
      (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
      (s u : ℚ[X]) (hs : 0 < h s) (hu : h s ≤ h u) :
      h (s+u) = h u ∨ h (s-u) = h u := by
    obtain ⟨S,gs,_⟩ := gr_top k h hh s
    obtain ⟨U,gu,nu⟩ := gr_top k h hh u
    have pos := hs.trans_le hu
    rcases gr_both gu gs (nu pos) hu with ⟨_,g,n⟩|⟨_,g,n⟩
    · exact Or.inl (gr_exact pos g n h hh)
    · exact Or.inr (gr_exact pos g n h hh)

  -- Use the product of the two roots of the quadratic in u.
  have vieta_weight (k : ℤ) (h : ℚ[X] → ℤ)
      (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
      (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
      (s u v w : ℚ[X]) (L : ℚ[X])
      (hs : 0 < h s) (gl : gr k (3*h s) L 0) (hu : 0 < h u) (hv : h s < h v)
      (hw : h w ≤ h v) (huv : h u < h s + 2*h v)
      (eq : s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w = L) :
      h (s*u+2*v*w) + h u = h s + 2*h v := by
    obtain ⟨S,gs,ns⟩ := gr_top k h hh s
    obtain ⟨U,gu,nu⟩ := gr_top k h hh u
    obtain ⟨V,gv,nv⟩ := gr_top k h hh v
    obtain ⟨W,gw,_⟩ := gr_top k h hh w
    obtain ⟨Z,gz,nz⟩ := gr_three_sq gv gw (nv (by omega)) hw
    have g := gr_mul (gr_mul (gr_three k) gs) gz
    have e : 3*(s*u+2*v*w)*u =
        L + -(s^3) + -(3*s*(v^2+w^2)) := by
      linear_combination eq
    have f := gr_add (gr_add (gr_lower gl (by omega : 3*h s < -1+h s+2*h v))
      (gr_lower (gr_neg (gr_cube gs)) (by omega))) (gr_neg g)
    rw [← e,zero_add,zero_add,one_mul] at f
    have nf := neg_ne_zero.mpr (mul_ne_zero (ns hs) nz)
    obtain ⟨B,gb,nb⟩ := gr_top k h hh (s*u+2*v*w)
    have p := gr_mul (gr_mul (gr_three k) gb) gu
    rw [one_mul] at p
    rcases lt_trichotomy (-1+h (s*u+2*v*w)+h u) (-1+h s+2*h v) with lo|same|hi
    · exact False.elim (nf (gr_unique f (gr_lower p lo)))
    · omega
    · exact False.elim (mul_ne_zero (nb (by omega)) (nu hu) (gr_unique p (gr_lower f hi)))
  have gr_power {k d : ℤ} {s : ℚ[X]} {S : (ZMod 3)[X]} (gs : gr k d s S)
      (n : ℕ) : gr k (n*d) (s^n) (S^n) := by
    induction n with
    | zero => simpa using gr_int k 1
    | succ n ih =>
      rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
      exact gr_mul ih gs
  have weight_power (k : ℤ) (h : ℚ[X] → ℤ)
      (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
      (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
      (s : ℚ[X]) (hs : 0 < h s) (n : ℕ) (hn : 0 < n) :
      h (s^n) = n*h s := by
    obtain ⟨S,gs,ns⟩ := gr_top k h hh s
    exact gr_exact (mul_pos (by exact_mod_cast hn) hs) (gr_power gs n)
      (pow_ne_zero _ (ns hs)) h hh
  have weight_mul (k : ℤ) (h : ℚ[X] → ℤ)
      (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
      (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
      {s u : ℚ[X]} (hs : 0 < h s) (hu : 0 < h u) :
      h (s*u) = h s + h u := by
    obtain ⟨S,gs,ns⟩ := gr_top k h hh s
    obtain ⟨U,gu,nu⟩ := gr_top k h hh u
    exact gr_exact (add_pos hs hu) (gr_mul gs gu) (mul_ne_zero (ns hs) (nu hu)) h hh
  have weight_neg (k : ℤ) (h : ℚ[X] → ℤ)
      (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
      (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
      {s : ℚ[X]} (hs : 0 < h s) : h (-s) = h s := by
    obtain ⟨S,gs,ns⟩ := gr_top k h hh s
    exact gr_exact hs (gr_neg gs) (neg_ne_zero.mpr (ns hs)) h hh
  have weight_cancel_power (k : ℤ) (h : ℚ[X] → ℤ)
      (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
      (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
      (s f : ℚ[X]) (hs : 0 < h s) (n : ℕ)
      (hl : n*h s < h (s^n*f)) : h f + n*h s = h (s^n*f) := by
    obtain ⟨S,gs,ns⟩ := gr_top k h hh s
    obtain ⟨F,gf,nf⟩ := gr_top k h hh f
    obtain ⟨M,gm,nm⟩ := gr_top k h hh (s^n*f)
    have gp := gr_mul (gr_power gs n) gf
    have h0 : 0 ≤ (n:ℤ)*h s := mul_nonneg (Int.natCast_nonneg n) hs.le
    rcases lt_trichotomy (n*h s + h f) (h (s^n*f)) with lo|same|hi
    · exact False.elim (nm (by omega) (gr_unique gm (gr_lower gp lo)))
    · omega
    · exact False.elim (mul_ne_zero (pow_ne_zero n (ns hs)) (nf (by omega))
        (gr_unique gp (gr_lower gm hi)))
  have res_eval {f : ℚ[X]} {F : (ZMod 3)[X]} (g : gr 0 0 f F) (x : ℤ) :
      residue (f.eval (x:ℚ)) (F.eval (x:(ZMod 3))) := by
    have rpow (i : ℕ) : residue ((x:ℚ)^i) ((x:(ZMod 3))^i) := by
      simpa using res_ofInt (x^i)
    let A := f.support ∪ F.support
    have eh {R : Type} [CommRing R] (p : R[X]) (y : R) (sub : p.support ⊆ A) :
        p.eval y = ∑ i ∈ A, p.coeff i * y^i := by
      rw [eval_eq_sum,Polynomial.sum_def]
      apply Finset.sum_subset sub
      intro i _ hi
      rw [notMem_support_iff.mp hi,zero_mul]
    rw [eh f _ Finset.subset_union_left, eh F _ Finset.subset_union_right]
    apply res_sum
    intro i _
    exact res_mul (by simpa using g i) (rpow i)
  have res_unique {x : ℚ} {r s : (ZMod 3)} (h : residue x r) (g : residue x s) : r = s := by
    have h' := res_add h (res_neg g)
    rw [add_neg_cancel] at h'
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using res_atZero h')
  have gr_line (P Q : ℤ) : gr 0 0 (16*(C (P:ℚ)*X+C (Q:ℚ))) (16*(C (P:(ZMod 3))*X+C (Q:(ZMod 3)))) := by
    have a := gr_mul (gr_int 0 P) (gr_var 0)
    have t := gr_mul (gr_int 0 16) (gr_add a (gr_int 0 Q))
    simpa only [Int.cast_ofNat,C_ofNat,zero_add] using t
  have gr_line_unit (P Q : ℤ) (hp : ¬(3:ℤ) ∣ P) :
      ∃ z : ℤ, (16*(C (P:(ZMod 3))*X+C (Q:(ZMod 3)))).eval (z:(ZMod 3)) ≠ 0 := by
    have p : (P:(ZMod 3)) ≠ 0 := fun e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd P 3).mp e)
    have n : (16:(ZMod 3)) ≠ 0 := by decide
    by_cases q : (Q:(ZMod 3)) = 0
    · exact ⟨1,by simp [q,n,p]⟩
    · exact ⟨0,by simp [q,n]⟩

  -- Evaluate at an integer where the line is a unit.
  have trace_not_divisor (h : ℚ[X] → ℤ)
      (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → 0*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
      (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ 0*i - padicValRat 3 (f.coeff i) = h f)) (hn : ∀ f, 0 ≤ h f)
      (s : ℚ[X]) (hs : 0 < h s) (Sval : ∀ y : ℤ, ∃ j : ℤ, s.eval (y:ℚ) = (j:ℚ))
      (P Q : ℤ) (hp : ¬(3:ℤ) ∣ P) (n : ℕ) :
      ¬ s ∣ (16*(C (P:ℚ)*X+C (Q:ℚ)))^n := by
    rintro ⟨r,er⟩
    obtain ⟨U,gs,ns⟩ := gr_top 0 h hh s
    obtain ⟨R,gh,nr⟩ := gr_top 0 h hh r
    have g := gr_mul gs gh
    rw [← er] at g
    have f := gr_power (gr_line P Q) n
    rw [mul_zero] at f
    have zero := gr_unique g (gr_lower f (add_pos_of_pos_of_nonneg hs (hn r)))
    have zr := (mul_eq_zero.mp zero).resolve_left (ns hs)
    have zh : h r = 0 := by
      have := hn r
      by_contra e
      exact nr (by omega) zr
    rw [zr,zh] at gh
    obtain ⟨z,hz⟩ := gr_line_unit P Q hp
    obtain ⟨i,ei⟩ := Sval z
    have ev := res_eval f z
    rw [er,eval_mul,ei,eval_pow] at ev
    have evr := res_eval gh z
    rw [eval_zero] at evr
    exact pow_ne_zero n hz (by simpa using res_unique ev (res_mul (res_ofInt i) evr))

  -- Clear a common denominator, keeping track of the shifts in weight.
  have scaled_weight (k : ℤ) (h : ℚ[X] → ℤ)
      (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
      (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
      (s u : ℚ[X]) (d p : ℕ) (hp : p ≤ d)
      (hs : 0 < h s) (hu : 0 < h u) :
      h (s^(d-p)*u) = d*h s + (h u - p*h s) := by
    rcases hp.eq_or_lt with rfl|lt
    · rw [Nat.sub_self,pow_zero,one_mul]
      omega
    have eq := weight_power k h hh s hs (d-p) (by omega)
    have p0 : 0 < h (s^(d-p)) := by
      rw [eq]
      exact mul_pos (by omega) hs
    rw [weight_mul k h hh p0 hu,eq,Nat.cast_sub hp]
    ring
  have scaled_mute (k : ℤ) (h : ℚ[X] → ℤ)
      (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
      (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
      {s L : ℚ[X]} (hs : 0 < h s) (gl : gr k (3*h s) L 0)
      (d : ℕ) (hd : 0 < d) :
      gr k (3*h (s^d)) ((s^(d-1))^3 * L) 0 := by
    obtain ⟨S,gs,_⟩ := gr_top k h hh s
    have a := gr_mul (gr_cube (gr_power gs (d-1))) gl
    rw [mul_zero,Nat.cast_sub hd,Nat.cast_one,
        show 3*(((d:ℤ)-1)*h s)+3*h s = 3*((d:ℤ)*h s) by ring,
        ← weight_power k h hh s hs d hd] at a
    exact a
  have move_weight (k : ℤ) (h : ℚ[X] → ℤ)
      (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
      (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
      (s u v w L : ℚ[X]) (d p q r : ℕ)
      (hd : 0 < d) (hp : p ≤ d) (hq : q ≤ d) (hr : r ≤ d) (lt : p < q+r)
      (b c : ℕ) (hc : 0 < c) (hbc : c ≤ b)
      (hs : 0 < h s) (gl : gr k (3*h s) L 0)
      (hu : h u = p*h s + (b:ℤ) + c) (hv : h v = q*h s + b)
      (hw : h w = r*h s + c)
      (eq : form (s^d) (s^(d-p)*u) (s^(d-q)*v) (s^(d-r)*w) = (s^(d-1))^3 * L) :
      h (-(s^(q+r-p)*u+2*v*w)) = ((q+r:ℕ):ℤ)*h s + ((b-c:ℕ):ℤ) := by
    have s0 := weight_power k h hh s hs d hd
    have ns : 0 < h (s^d) := by rw [s0]; exact mul_pos (by omega) hs
    have up := mul_nonneg (Int.natCast_nonneg p) hs.le
    have vp := mul_nonneg (Int.natCast_nonneg q) hs.le
    have wp := mul_nonneg (Int.natCast_nonneg r) hs.le
    have x := scaled_weight k h hh s u d p hp hs (by omega)
    have y := scaled_weight k h hh s v d q hq hs (by omega)
    have z := scaled_weight k h hh s w d r hr hs (by omega)
    have a := vieta_weight k h hh _ _ _ _ _ ns (scaled_mute k h hh hs gl d hd)
      (by omega) (by omega) (by omega) (by omega) eq
    have pos : 0 < h (s^d*(s^(d-p)*u)+2*(s^(d-q)*v)*(s^(d-r)*w)) := by omega
    have neg := weight_neg k h hh pos
    rw [raw_move s u v w d p q r hp hq hr lt] at neg
    have split : ((2*d-(q+r):ℕ):ℤ)*h s = 2*((d:ℤ)*h s)-((q+r:ℕ):ℤ)*h s := by
      rw [Nat.cast_sub (by omega : q+r ≤ 2*d),Nat.cast_mul,Nat.cast_ofNat]
      ring
    have qr := mul_pos (show 0 < ((q+r:ℕ):ℤ) by omega) hs
    have step := weight_cancel_power k h hh s (-(s^(q+r-p)*u+2*v*w)) hs (2*d-(q+r)) (by omega)
    omega
  refine ⟨height_balance,weights_offset,weights_both,trace_not_divisor,?_⟩
  intro k h hh s u v w P Q d p q r hd hp hq hr lt b c hc hbc hs hk hu hv hw eq
  exact move_weight k h hh s u v w _ d p q r hd hp hq hr lt b c hc hbc hs
    (gr_mute P Q (by omega) hk) hu hv hw eq

/-- For any ordering at an integer radius k ≥ 0, four signed pairs
reach depth at least 19+43k and five reach at least 14+33k. -/
lemma pair_bounds (k : ℤ) (h : ℚ[X] → ℤ)
    (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f)) (hk : 0 ≤ k)
    (s u v w : ℚ[X]) (P Q : ℤ)
    (hs : 14+33*k ≤ h s) (ht : 23+53*k ≤ h u)
    (hu : h v ≤ h u) (hv : h w ≤ h v)
    (eq : s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w = 16 * (C (P:ℚ) * X + C (Q:ℚ))) :
    h s + h u = h v + h w ∧ h s < h v ∧ h s ≤ h w ∧
    19+43*k ≤ h v ∧
    h (s+u) = h u ∧ h (s-u) = h u ∧
    h (s+v) = h v ∧ h (s-v) = h v ∧
    (h (s+w) = h w ∨ h (s-w) = h w) ∧
    (h v < h u → h s < h w ∧ h (s+w) = h w ∧ h (s-w) = h w) := by
  obtain ⟨balance,offset,both,_,_⟩ := weight_laws
  obtain ⟨sv,sw,eqw⟩ := balance k h hh s u v w P Q (by omega) (by omega) hu hv eq
  obtain ⟨up,um⟩ := offset k h hh s u (by omega) (by omega)
  obtain ⟨vp,vm⟩ := offset k h hh s v (by omega) sv
  exact ⟨eqw,sv,sw,by omega,up,um,vp,vm,both k h hh s w (by omega) sw,
    fun lt => ⟨by omega,offset k h hh s w (by omega) (by omega)⟩⟩

set_option maxHeartbeats 1400000 in
/-- Euclidean descent with polynomial numerators. The normalized variables
are u/s^p, v/s^q, w/s^r with excesses b+c, b, c.
The invariant b*r+c*q records the growth of the denominators. -/
lemma descend (k : ℤ) (h : ℚ[X] → ℤ)
    (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
    (s u v w : ℚ[X]) (P Q : ℤ) (d p q r : ℕ)
    (hd : 0 < d) (hp : p ≤ d) (hq : q ≤ d) (hr : r ≤ d) (lt : p < q+r)
    (b c : ℕ) (hc : 0 < c) (hbc : c ≤ b)
    (hs : 0 < h s) (hk : k < 3*h s)
    (hu : h u = p*h s + (b:ℤ) + c) (hv : h v = q*h s + b)
    (hw : h w = r*h s + c)
    (eq :
      let form (s u v w : ℚ[X]) := s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w
      form (s^d) (s^(d-p)*u) (s^(d-q)*v) (s^(d-r)*w) = (s^(d-1))^3 * (16*(C (P:ℚ)*X+C (Q:ℚ))))
    (sv : (∀ z : ℤ, ∃ i : ℤ, s.eval (z:ℚ) = (i:ℚ)))
    (uv : (∀ z : ℤ, ∃ i : ℤ, u.eval (z:ℚ) = (i:ℚ)))
    (vv : (∀ z : ℤ, ∃ i : ℤ, v.eval (z:ℚ) = (i:ℚ)))
    (wv : (∀ z : ℤ, ∃ i : ℤ, w.eval (z:ℚ) = (i:ℚ)))
    (pole : ∀ n : ℕ, ¬ s ∣ (u*v*w)^n) (ns : s ≠ 0)
    (qp : 0 < q) (rp : 0 < r) (cop : Nat.Coprime q r) :
    ∃ (P' Q' g : ℕ) (x y z : ℚ[X]),
      0 < P' ∧ 0 < Q' ∧ 0 < g ∧ Nat.Coprime P' Q' ∧ g = Nat.gcd b c ∧ (P'+Q')*g = b*r+c*q ∧
      (∀ t : ℤ, ∃ i : ℤ, x.eval (t:ℚ) = (i:ℚ)) ∧
      (∀ t : ℤ, ∃ i : ℤ, y.eval (t:ℚ) = (i:ℚ)) ∧
      (∀ t : ℤ, ∃ i : ℤ, z.eval (t:ℚ) = (i:ℚ)) ∧
      h x = P'*h s + g ∧ h y = Q'*h s + g ∧ h z = ((P'+Q':ℕ):ℤ)*h s ∧
      s ∣ z+2*x*y ∧ (∀ n : ℕ, ¬ s ∣ (x*y*z)^n) ∧
      s^(2*(P'+Q')) + 3*((s^Q'*x)^2+(s^P'*y)^2+z^2) + 6*x*y*z =
        s^(2*(P'+Q')-3)*(16*(C (P:ℚ)*X+C (Q:ℚ))) := by
  let form (s u v w : ℚ[X]) := s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w
  have form_swap (s u v w : ℚ[X]) : form s u v w = form s v u w := by
    unfold form
    ring
  have form_flip (s u v w : ℚ[X]) : form s u v w = form s u w v := by
    unfold form
    ring
  have form_scaled (t s u v w : ℚ[X]) :
      form (t*s) (t*u) (t*v) (t*w) = t^3 * form s u v w := by
    unfold form
    ring
  have form_mutate (s u v w : ℚ[X]) :
      form (s*s) (-(s*u+2*v*w)) (s*v) (s*w) = s^3 * form s u v w := by
    unfold form
    ring
  have form_lower (s u v w L : ℚ[X]) (hs : s ≠ 0) (d e : ℕ)
      (hd : 0 < d) (he : d ≤ e)
      (eq : form (s^e) (s^(e-d)*u) (s^(e-d)*v) (s^(e-d)*w) = (s^(e-1))^3 * L) :
      form (s^d) u v w = (s^(d-1))^3 * L := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (pow_ne_zero (e-d) hs))
    rw [← form_scaled,← pow_add,Nat.sub_add_cancel he,eq,← mul_assoc,← mul_pow,
        ← pow_add,show e-d+(d-1) = e-1 by omega]
  have raw_stay (s v : ℚ[X]) (d q : ℕ) (hq : q ≤ d) :
      s^d*(s^(d-q)*v) = s^(2*d-q)*v := by
    rw [← mul_assoc,← pow_add,show d+(d-q) = 2*d-q by omega]
  have form_move (s u v w L : ℚ[X]) (d p q r : ℕ)
      (hd : 0 < d) (hp : p ≤ d) (hq : q ≤ d) (hr : r ≤ d) (lt : p < q+r)
      (eq : form (s^d) (s^(d-p)*u) (s^(d-q)*v) (s^(d-r)*w) = (s^(d-1))^3 * L) :
      form (s^(2*d)) (s^(2*d-q)*v) (s^(2*d-r)*w) (s^(2*d-(q+r))*(-(s^(q+r-p)*u+2*v*w))) =
        (s^(2*d-1))^3 * L := by
    have t := form_mutate (s^d) (s^(d-p)*u) (s^(d-q)*v) (s^(d-r)*w)
    rw [eq,← mul_assoc _ _ L,← mul_pow _ _ 3,← pow_add s d (d-1),show d+(d-1)=2*d-1 by omega,
        ← pow_add,show d+d=2*d by omega,raw_move s u v w d p q r hp hq hr lt,
        raw_stay s v d q hq,raw_stay s w d r hr,form_swap,form_flip] at t
    exact t
  have form_terminal (s x y z L : ℚ[X]) (d p q : ℕ)
      (hs : s ≠ 0) (hp : 0 < p) (hq : 0 < q) (h : p+q ≤ d)
      (eq : form (s^d) (s^(d-p)*x) (s^(d-q)*y) (s^(d-(p+q))*z) = (s^(d-1))^3 * L) :
      s^(2*(p+q)) + 3*((s^q*x)^2+(s^p*y)^2+z^2) + 6*x*y*z =
        s^(2*(p+q)-3)*L := by
    have t : form (s^(p+q)) (s^q*x) (s^p*y) z = (s^(p+q-1))^3 * L := by
      apply form_lower s _ _ _ _ hs (p+q) d (by omega) h
      rw [← mul_assoc _ _ x,← mul_assoc _ _ y,← pow_add,← pow_add,
        show d-(p+q)+q=d-p by omega,show d-(p+q)+p=d-q by omega]
      exact eq
    apply mul_left_cancel₀ (pow_ne_zero (p+q) hs)
    rw [← mul_assoc (s^(p+q)) _ L,← pow_add,show p+q+(2*(p+q)-3) = (p+q-1)*3 by omega,
        pow_mul s (p+q-1) 3,← t,show 2*(p+q)=(p+q)*2 by omega,pow_mul, pow_add]
    unfold form
    ring
  let L := 16*(C (P:ℚ)*X+C (Q:ℚ))
  obtain ⟨_,_,_,_,move_weight⟩ := weight_laws
  let a := (-(s^(q+r-p)*u+2*v*w))
  have dpos : 0 < q+r-p := by omega
  have av := retained_values s u v w (q+r-p) sv uv vv wv
  have pn := retained_poles s u v w (q+r-p) dpos pole
  have ha : h a = ((q+r:ℕ):ℤ)*h s + ((b-c:ℕ):ℤ) :=
    move_weight k h hh s u v w P Q d p q r hd hp hq hr lt b c hc hbc hs hk hu hv hw eq
  have em := form_move s u v w L d p q r hd hp hq hr lt eq
  have newpole (n : ℕ) : ¬ s ∣ (v*w*a)^n := by
    rw [mul_comm (v*w),← mul_assoc]
    exact pn n
  rcases hbc.eq_or_lt with same|less
  · refine ⟨q,r,b,v,w,a,qp,rp,by omega,cop,by simp [same],?_,vv,wv,av,hv,?_,?_,?_,newpole,?_⟩
    · rw [same]; ring
    · rw [hw,same]
    · simpa [same] using ha
    · unfold a
      rw [neg_add,add_assoc,neg_add_cancel,add_zero]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ dpos.ne') _)
    · exact form_terminal s v w a L (2*d) q r ns qp rp (by omega) em
  have e : b*r+c*q = c*(q+r)+(b-c)*r := by
    rw [mul_add,Nat.sub_mul]
    have le := Nat.mul_le_mul_right r hbc
    omega
  have x' : h v = q*h s + (c:ℤ) + ((b-c:ℕ):ℤ) := by omega

  -- The two possible orders encode one subtraction of the Euclidean algorithm.
  have gc : Nat.gcd b c = Nat.gcd (b-c) c := by
    have x := Nat.gcd_add_self_left c (b-c)
    rwa [Nat.sub_add_cancel hbc] at x
  rcases le_total (b-c) c with le|le
  · rw [e,gc,Nat.gcd_comm (b-c)]
    exact descend k h hh s v w a P Q (2*d) q r (q+r)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      c (b-c) (by omega) le hs hk x' hw ha em sv vv wv av newpole ns rp
      (by omega) (Nat.coprime_add_self_right.mpr cop.symm)
  · rw [e,gc,add_comm (c*(q+r))]
    rw [form_flip (s^(2*d))] at em
    have pol (n : ℕ) : ¬ s ∣ (v*a*w)^n := by
      rw [mul_comm v]
      exact pn n
    exact descend k h hh s v a w P Q (2*d) q (q+r) r
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (b-c) c hc le hs hk (by omega) ha hw em sv vv av wv pol ns
      (by omega) rp (Nat.coprime_add_self_left.mpr cop)
termination_by b+c
decreasing_by all_goals omega

/-! ## The two remaining obstructions -/

/-- The two largest depths are already equal. -/
def H1 : Prop :=
  ∀ (s x y z : ℚ[X]) (P Q : ℤ) (h : ℚ[X] → ℤ),
    ¬ (3 : ℤ) ∣ P →
    (∀ t : ℤ, ∃ i : ℤ, s.eval (t:ℚ) = (i:ℚ)) →
    (∀ t : ℤ, ∃ i : ℤ, x.eval (t:ℚ) = (i:ℚ)) →
    (∀ t : ℤ, ∃ i : ℤ, y.eval (t:ℚ) = (i:ℚ)) →
    (∀ t : ℤ, ∃ i : ℤ, z.eval (t:ℚ) = (i:ℚ)) →
    (∃ j : ℕ, 33 ≤ j ∧ (3:ℕ)^14 ∣ (s.coeff j).den) →
    (∀ f, 0 ≤ h f) →
    ((∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → -padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ -padicValRat 3 (f.coeff i) = h f)) →
    14 ≤ h s →
    23 ≤ h x → h s < h x → h x = h y → h z = h s →
    (∃ j : ℕ, 53 ≤ j ∧ ((3:ℕ)^23 ∣ (x.coeff j).den ∨
      (3:ℕ)^23 ∣ (y.coeff j).den ∨ (3:ℕ)^23 ∣ (z.coeff j).den)) →
    (∀ n : ℕ, ¬ s ∣ (x*y*z)^n) →
    s^3 + 3*s*(x^2+y^2+z^2) + 6*x*y*z = 16*(C (P:ℚ)*X+C (Q:ℚ)) → False

/-- The equal-depth end of a nonempty Vieta descent.
The three normalized denominators are s^p, s^q and s^(p+q). -/
def H2 : Prop :=
  ∀ (s x y z : ℚ[X]) (P Q : ℤ) (h : ℚ[X] → ℤ),
    ¬ (3 : ℤ) ∣ P →
    (∀ t : ℤ, ∃ i : ℤ, s.eval (t:ℚ) = (i:ℚ)) →
    (∀ t : ℤ, ∃ i : ℤ, x.eval (t:ℚ) = (i:ℚ)) →
    (∀ t : ℤ, ∃ i : ℤ, y.eval (t:ℚ) = (i:ℚ)) →
    (∀ t : ℤ, ∃ i : ℤ, z.eval (t:ℚ) = (i:ℚ)) →
    (∃ j : ℕ, 33 ≤ j ∧ (3:ℕ)^14 ∣ (s.coeff j).den) →
    (∀ f, 0 ≤ h f) →
    ((∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → -padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ -padicValRat 3 (f.coeff i) = h f)) →
    14 ≤ h s →
    ∀ p q g : ℕ, 0 < p → 0 < q → 0 < g → Nat.Coprime p q →
    23 ≤ h s + (((p+q)*g:ℕ):ℤ) →
    h x = p*h s + g → h y = q*h s + g → h z = ((p+q:ℕ):ℤ)*h s →
    s ∣ z+2*x*y → (∀ n : ℕ, ¬ s ∣ (x*y*z)^n) →
    s^(2*(p+q)) + 3*((s^q*x)^2+(s^p*y)^2+z^2) + 6*x*y*z =
      s^(2*(p+q)-3)*(16*(C (P:ℚ)*X+C (Q:ℚ))) → False

lemma terminal_cases (h1 : H1) (h2 : H2)
    (s u v w : ℚ[X]) (P Q : ℤ) (hp : ¬(3:ℤ) ∣ P)
    (sv : (∀ z : ℤ, ∃ i : ℤ, s.eval (z:ℚ) = (i:ℚ)))
    (uv : (∀ z : ℤ, ∃ i : ℤ, u.eval (z:ℚ) = (i:ℚ)))
    (vv : (∀ z : ℤ, ∃ i : ℤ, v.eval (z:ℚ) = (i:ℚ)))
    (wv : (∀ z : ℤ, ∃ i : ℤ, w.eval (z:ℚ) = (i:ℚ)))
    (sw : ∃ j : ℕ, 33 ≤ j ∧ (3:ℕ)^14 ∣ (s.coeff j).den)
    (uw : ∃ j : ℕ, 53 ≤ j ∧ ((3:ℕ)^23 ∣ (u.coeff j).den ∨
      (3:ℕ)^23 ∣ (v.coeff j).den ∨ (3:ℕ)^23 ∣ (w.coeff j).den))
    (h : ℚ[X] → ℤ)
    (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → 0*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ 0*i - padicValRat 3 (f.coeff i) = h f)) (hn : ∀ f, 0 ≤ h f)
    (hv : h v ≤ h u) (hw : h w ≤ h v)
    (eq : s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w = 16 * (C (P:ℚ) * X + C (Q:ℚ))) : False := by
  have dh : ((∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → -padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ -padicValRat 3 (f.coeff i) = h f)) := by
    simpa only [zero_mul,zero_sub] using hh
  obtain ⟨i,hi33,hi⟩ := sw
  obtain ⟨ns,hs⟩ := weight_from_den 0 h hh s i 14 (by decide) hi
  have sn : s ≠ 0 := fun he => ns (by rw [he,coeff_zero])
  have high : 23 ≤ h u := by
    obtain ⟨j,_,e|e|e⟩ := uw
    · simpa using (weight_from_den 0 h hh u j 23 (by decide) e).2
    · exact le_trans (by simpa using (weight_from_den 0 h hh v j 23 (by decide) e).2) hv
    · exact le_trans (by simpa using (weight_from_den 0 h hh w j 23 (by decide) e).2) (hw.trans hv)
  obtain ⟨balance,_,_,pole,_⟩ := weight_laws
  have ds : 14 ≤ h s := by simpa using hs
  obtain ⟨lt,le,add⟩ := balance 0 h hh s u v w P Q (by omega) (by omega) hv hw eq
  have np := initial_poles s u v w P Q (pole h hh hn s (by omega) sv P Q hp) eq
  rcases le.eq_or_lt with same|more
  · exact h1 s u v w P Q h hp sv uv vv wv ⟨i,hi33,hi⟩ hn dh ds high
      (by omega) (by omega) same.symm uw np eq
  let b := (h v-h s).toNat
  let c := (h w-h s).toNat
  have hb : (b:ℤ) = h v-h s := by unfold b; omega
  have hc : (c:ℤ) = h w-h s := by unfold c; omega
  obtain ⟨p,q,g,x,y,z,pp,qp,gp,cop,_,scale,xv,yv,zv,hx,hy,hz,div,notdiv,em⟩ :=
    descend 0 h hh s u v w P Q 1 1 1 1 (by decide) le_rfl le_rfl le_rfl
      (by decide) b c (by omega) (by omega) (by omega) (by omega)
      (by simp only [Nat.cast_one,one_mul]; omega) (by simp only [Nat.cast_one,one_mul]; omega) (by simp only [Nat.cast_one,one_mul]; omega) (by simpa using eq)
      sv uv vv wv np sn (by decide) (by decide) (by decide)
  apply h2 s x y z P Q h hp sv xv yv zv ⟨i,hi33,hi⟩ hn dh ds
    p q g pp qp gp cop _ hx hy hz div notdiv em
  rw [scale,mul_one,mul_one]
  omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_mo_446494_R1_H2_R1.H3 := by
  intro h1 h2 s u v R P Q hp sv uv vv sw uw square val
  obtain ⟨h,hn,hh⟩ := has_weights 0
  have sn : s ≠ 0 := by
    obtain ⟨i,_,dv⟩ := sw
    have a := (weight_from_den 0 h hh s i 14 (by decide) dv).1
    exact fun e => a (by rw [e,coeff_zero])
  have div (y : ℤ) : ∃ n : ℤ,
      (R-u*v).eval (y:ℚ) = s.eval (y:ℚ)*(n:ℚ) := by
    obtain ⟨n,e⟩ := val y
    exact ⟨n,by rw [eval_sub,e]; ring⟩
  obtain ⟨w,hw,wv⟩ := lift_divisor s (R-u*v) sn div
  have eq : s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w = 16*(C (P:ℚ)*X+C (Q:ℚ)) := by
    rw [show R = s*w+u*v from sub_eq_iff_eq_add.mp hw] at square
    apply mul_left_cancel₀ sn
    linear_combination square
  obtain ⟨j,hj,dj⟩ := uw
  rcases le_total (h v) (h u) with _|_
  · rcases le_total (h w) (h v) with _|_
    · exact terminal_cases h1 h2 s u v w P Q hp sv uv vv wv sw
        ⟨j,hj,Or.inl dj⟩ h hh hn (by omega) (by omega)
        eq
    · rcases le_total (h w) (h u) with _|_
      · exact terminal_cases h1 h2 s u w v P Q hp sv uv wv vv sw
          ⟨j,hj,Or.inl dj⟩ h hh hn (by omega) (by omega)
          (by linear_combination eq)
      · exact terminal_cases h1 h2 s w u v P Q hp sv wv uv vv sw
          ⟨j,hj,Or.inr (Or.inl dj)⟩ h hh hn (by omega) (by omega)
          (by linear_combination eq)
  · rcases le_total (h w) (h u) with _|_
    · exact terminal_cases h1 h2 s v u w P Q hp sv vv uv wv sw
        ⟨j,hj,Or.inr (Or.inl dj)⟩ h hh hn (by omega) (by omega)
        (by linear_combination eq)
    · rcases le_total (h w) (h v) with _|_
      · exact terminal_cases h1 h2 s v w u P Q hp sv vv wv uv sw
          ⟨j,hj,Or.inr (Or.inr dj)⟩ h hh hn (by omega) (by omega)
          (by linear_combination eq)
      · exact terminal_cases h1 h2 s w v u P Q hp sv wv vv uv sw
          ⟨j,hj,Or.inr (Or.inr dj)⟩ h hh hn (by omega) (by omega)
          (by linear_combination eq)

end OMA.R_mo_446494_R1_H2_R1_H3_R1
