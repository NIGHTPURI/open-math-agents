import OMAReductions.R_oeis_a126326_R1
import Mathlib

/-!
# Two large divisors in the greedy recurrence A126326

This reduces the subset-product question in @masmt555's #125829
to two statements about simultaneous divisibility in a pair of cubic
recurrences. The two statements are sufficient conditions.
They are not assumed to be equivalent to the original problem.

* If a product occurs, take the two largest non-seed factors at
  indices `i ≥ j`. The remaining question mentions no seed subsets.
* The archimedean estimate and the norm of a shifted cubic unit control
  a quotient. Modulo 9 and by parity at 2, the quadratic term in the
  norm expansion cannot vanish. Since the quotient is itself a subset
  product, it contains a controlled power of 2. That power forces the
  quadratic term to be large. This gives `4*i+1 < 3*k`.
* The product of even the full prefix through j times the factor
  at i is below `X (i+67+(j+1)*(j+18))`. Thus the second-largest
  index must grow at least on the order of the square root of k.

Credit: @NIGHTPURI. The spectral estimate, positive recurrence
tests, short-gap certificate and recurrence bookkeeping are adapted
from @Ixionnyu's #259959 under Apache-2.0. The error ratio is sharpened
to 100/203, and all required lemmas are proved in this file.
https://github.com/Ixionnyu/open-math-agents/blob/b515cb42e262b4a3a6fb20df1ec8939be750dbd6/reductions/oeis-a126326.R1.H1.R1.lean
-/

/-! ## The quadratic term of the norm -/

namespace PairDivisor

/- Odd normalized traces at multiples of three. This works at once for the
ordinary trace and for the trace on pairwise products of the roots. -/

lemma odd_triple (f : ℕ → ℤ) (a b c p : ℤ) (hc : Odd c) (hp : Even p)
    (h : ∀ m, f (m+3) = p*(a*f (m+2)+b*f (m+1)+c*f m))
    (h0 : Odd (f 0)) (h1 : Even (f 1)) (h2 : Even (f 2)) (n : ℕ) :
    ∃ u : ℤ, Odd u ∧ f (3*n) = p^n*u := by
  suffices ∃ u v w : ℤ, Odd u ∧ Even v ∧ Even w ∧ f (3*n) = p^n*u ∧
      f (3*n+1) = p^n*v ∧ f (3*n+2) = p^n*w by
    obtain ⟨u, _, _, hu, _, _, h₀, _⟩ := this
    exact ⟨u,hu,h₀⟩
  induction n with
  | zero => exact ⟨f 0,f 1,f 2,h0,h1,h2,by simp⟩
  | succ n ih =>
    obtain ⟨u,v,w,hu,hv,hw,eu,ev,ew⟩ := ih
    let l := a*w+b*v+c*u
    let m := a*(p*l)+b*w+c*v
    let r := a*(p*m)+b*(p*l)+c*w
    have hl : Odd l := ((hw.mul_left a).add (hv.mul_left b)).add_odd (hc.mul hu)
    have hm : Even m :=
      (((hp.mul_right l).mul_left a).add (hw.mul_left b)).add (hv.mul_left c)
    have hr : Even r :=
      (((hp.mul_right m).mul_left a).add ((hp.mul_right l).mul_left b)).add (hw.mul_left c)
    have e₀ : f (3*n+3) = p^(n+1)*l := by
      rw [h, eu, ev, ew, pow_succ]; unfold l; ring
    have e₁ : f (3*n+4) = p^(n+1)*m := by
      rw [h (3*n+1), ev, ew, e₀, pow_succ]; unfold m; ring
    have e₂ : f (3*n+5) = p^(n+1)*r := by
      rw [h (3*n+2), ew, e₀, e₁, pow_succ]; unfold r; ring
    rw [Nat.mul_succ]
    exact ⟨l,m,r,hl,hm,hr,e₀,e₁,e₂⟩

lemma dyadic_irreducible (u v : ℤ) (hu : Odd u) (hv : Odd v)
    (n : ℕ) (q : ℤ) : q^2 - 2^n*u*q + 4^n*v ≠ 0 := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  induction n generalizing q with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, one_mul, ha, hb]
    intro eq
    rcases Int.even_or_odd q with ⟨t,ht⟩ | ⟨t,ht⟩ <;> rw [ht] at eq <;>
      ring_nf at eq <;> omega
  | succ n ih =>
    rw [pow_succ (2:ℤ) n, pow_succ (4:ℤ) n]
    intro eq
    have even : Even q := by
      rcases Int.even_or_odd q with h | ⟨t,ht⟩
      · exact h
      rw [ht] at eq
      ring_nf at eq
      omega
    obtain ⟨t,rfl⟩ := even
    have he : (4:ℤ) * (t^2 - 2^n*u*t + 4^n*v) = 0 := by linear_combination eq
    exact ih t ((mul_eq_zero.mp he).resolve_left (by decide))

end PairDivisor

namespace PairDivisor
open scoped Fin.CommRing

lemma tabulate (f : ℕ → ℤ) (g : Fin 6 → ZMod 9) (a b c : ℤ)
    (h : ∀ n, f (n+3) = a*f (n+2)+b*f (n+1)+c*f n)
    (init : (f 0 : ZMod 9) = g 0 ∧ (f 1 : ZMod 9) = g 1 ∧ (f 2 : ZMod 9) = g 2)
    (check : ∀ i : Fin 6, g (i+3) = a*g (i+2)+b*g (i+1)+c*g i)
    (n : ℕ) : (f n : ZMod 9) = g (n : Fin 6) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 3
    · interval_cases n
      · exact init.1
      · exact init.2.1
      · exact init.2.2
    obtain ⟨n,rfl⟩ : ∃ i, n=i+3 := ⟨n-3,by omega⟩
    rw [h, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul,
      ih (n+2) (by omega), ih (n+1) (by omega), ih n (by omega)]
    push_cast
    exact (check n).symm

/- The norm of q minus a shifted unit has the shape q(q²-Tq+S)-N.
A root of the quadratic is incompatible with being the quotient.
For shifts not divisible by 3 we need only residues mod 9. At a shift 3n
both normalized traces are odd, so there is no integer root. -/
set_option maxHeartbeats 900000 in
lemma not_quadratic (u v : Bool) (X Y T S : ℕ → ℤ)
    (rx : ∀ n, X (n+3) = 2*X (n+2)+4*X (n+1)-2*X n)
    (ry : ∀ n, Y (n+3) = 2*Y (n+2)+4*Y (n+1)-2*Y n)
    (rt : ∀ n, T (n+3) = 2*T (n+2)+4*T (n+1)-2*T n)
    (rs : ∀ n, S (n+3) = -4*S (n+2)+4*S (n+1)+4*S n)
    (x0 : (X 0,X 1,X 2) = ((15620,48364,149028) : ℤ × ℤ × ℤ))
    (y0 : (Y 0,Y 1,Y 2) = ((19556,61552,188140) : ℤ × ℤ × ℤ))
    (t0 : (T 0,T 1,T 2) = if u=v then (3,2,12) else if u then (-9,-2,6) else (9,-8,30))
    (s0 : (S 0,S 1,S 2) = if u=v then (3,-4,24) else if u then (-9,-10,-12) else (9,-46,216))
    (i d : ℕ) (q : ℤ)
    (hit : (if v then Y (i+d) else X (i+d)) = q * (if u then Y i else X i)) :
    q^2 - T d*q + S d ≠ 0 := by
  have ti : Odd (T 0) ∧ Even (T 1) ∧ Even (T 2) := by
    cases u <;> cases v <;> simp at t0 <;> rw [t0.1,t0.2.1,t0.2.2] <;> norm_num
  have si : Odd (S 0) ∧ Even (S 1) ∧ Even (S 2) := by
    cases u <;> cases v <;> simp at s0 <;> rw [s0.1,s0.2.1,s0.2.2] <;> norm_num
  by_cases hd : 3 ∣ d
  · obtain ⟨n,rfl⟩ := hd
    obtain ⟨a,ha,ea⟩ := odd_triple T 1 2 (-1) 2 (by norm_num) (by norm_num)
      (fun w => by rw [rt]; ring) ti.1 ti.2.1 ti.2.2 n
    obtain ⟨b,hb,eb⟩ := odd_triple S (-1) 1 1 4 (by norm_num) (by norm_num)
      (fun w => by rw [rs]; ring) si.1 si.2.1 si.2.2 n
    rw [ea,eb]
    exact dyadic_irreducible a b ha hb n q
  let Z₉ : Bool → Fin 6 → ZMod 9 := fun p =>
    if p then ![8,1,4,5,6,6] else ![5,7,6,3,7,5]
  let T₉ : Bool → Bool → Fin 6 → ZMod 9 := fun p w =>
    if p=w then ![3,2,3,8,6,2] else if p then ![0,7,6,4,0,4] else ![0,1,3,1,3,4]
  let S₉ : Bool → Bool → Fin 6 → ZMod 9 := fun p w =>
    if p=w then ![3,5,6,8,3,8] else if p then ![0,8,6,8,6,5] else ![0,8,0,5,3,8]
  have modx := tabulate X (Z₉ false) 2 4 (-2)
    (fun n => by rw [rx]; ring)
    (by simp only [Prod.mk.injEq] at x0;rw [x0.1,x0.2.1,x0.2.2]; decide +kernel)
    (by decide +kernel)
  have mody := tabulate Y (Z₉ true) 2 4 (-2)
    (fun n => by rw [ry]; ring)
    (by simp only [Prod.mk.injEq] at y0;rw [y0.1,y0.2.1,y0.2.2]; decide +kernel)
    (by decide +kernel)
  have modt := tabulate T (T₉ u v) 2 4 (-2) (fun n => by rw [rt];ring)
    (by cases u <;> cases v <;> simp at t0 <;> rw [t0.1,t0.2.1,t0.2.2] <;> decide +kernel)
    (by cases u <;> cases v <;> decide +kernel)
  have mods := tabulate S (S₉ u v) (-4) 4 4 rs
    (by cases u <;> cases v <;> simp at s0 <;> rw [s0.1,s0.2.1,s0.2.2] <;> decide +kernel)
    (by cases u <;> cases v <;> decide +kernel)
  have tbl : ∀ a b : Bool, ∀ j l : Fin 6, ∀ z : ZMod 9,
      ¬ 3 ∣ l.val → Z₉ b (j+l) = z*Z₉ a j →
        z^2-T₉ a b l*z+S₉ a b l ≠ 0 := by decide +kernel
  have hh : Z₉ v ((i : Fin 6) + d) = (q : ZMod 9)*Z₉ u (i : Fin 6) := by
    rw [← Nat.cast_add]
    have hq := congrArg (Int.cast : ℤ → ZMod 9) hit
    rw [Int.cast_mul] at hq
    cases u <;> cases v <;> simp only [Bool.false_eq_true, if_false, if_true, modx, mody] at hq <;>
      exact hq
  intro hz
  have he := congrArg (Int.cast : ℤ → ZMod 9) hz
  rw [Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_zero,modt,mods] at he
  apply tbl u v i d q _ hh he
  change ¬ 3 ∣ (d%6)
  omega

end PairDivisor

/-! ## Powers of two in three-step recurrences -/

namespace PairDivisor

open Finset

/- A common divisibility calculation works for the two sequences and
both traces. Every three steps contribute a further factor p. -/
lemma three_gain (f : ℕ → ℤ) (a b c p : ℤ) (l : ℕ)
    (h : ∀ m, f (m+3) = p*(a*f (m+2)+b*f (m+1)+c*f m))
    (init : p^l ∣ f 0 ∧ p^l ∣ f 1 ∧ p^l ∣ f 2)
    (n : ℕ) : p^(n/3+l) ∣ f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h₀ : n < 3
    · rw [Nat.div_eq_of_lt h₀,zero_add]
      interval_cases n
      · exact init.1
      · exact init.2.1
      · exact init.2.2
    obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
    have aux (j : ℕ) (h₁ : m ≤ j) (h₂ : j < m+3) : p^(m/3+l) ∣ f j :=
      dvd_trans (pow_dvd_pow _ (by omega : m/3+l ≤ j/3+l)) (ih j h₂)
    rw [show (m+3)/3+l = m/3+l+1 by omega,pow_succ',h]
    apply mul_dvd_mul_left
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (aux _ (by omega) (by omega)) _)
      (dvd_mul_of_dvd_right (aux _ (by omega) (by omega)) _))
      (dvd_mul_of_dvd_right (aux _ (by omega) (by omega)) _)

lemma factor_twos (Z : ℕ → ℕ)
    (h : ∀ n, (Z (n+3) : ℤ) = 2*Z (n+2)+4*Z (n+1)-2*Z n)
    (ini : 4 ∣ Z 0 ∧ 4 ∣ Z 1 ∧ 4 ∣ Z 2) (i : ℕ) :
    2^(i/3+2) ∣ Z i := by
  have hv := three_gain (fun j => (Z j : ℤ)) 1 2 (-1) 2 2 (by
    intro n; rw [h]; ring) (by norm_num; exact_mod_cast ini) i
  exact_mod_cast hv

/- No uniform upper bound on the valuation of Y is needed. -/
lemma quadratic_bound (T S : ℕ → ℤ)
    (rt : ∀ n, T (n+3) = 2*T (n+2)+4*T (n+1)-2*T n)
    (rs : ∀ n, S (n+3) = -4*S (n+2)+4*S (n+1)+4*S n)
    (b : ℤ) (d n : ℕ) (h : n ≤ d/3) (hd : 2^n ∣ b)
    (hn : b^2 - T d*b + S d ≠ 0) :
    (4 : ℝ)^n ≤ |(b : ℝ)^2 - ↑(T d)*b + S d| := by
  have ht : 2^n ∣ T d := dvd_trans (pow_dvd_pow _ h)
    (three_gain T 1 2 (-1) 2 0 (fun j => by rw [rt]; ring) (by simp) d)
  have hs : 4^n ∣ S d := dvd_trans (pow_dvd_pow _ h)
    (three_gain S (-1) 1 1 4 0 (fun j => by rw [rs]; ring) (by simp) d)
  have hq : (4:ℤ)^n ∣ b^2 - T d*b + S d := by
    refine dvd_add ?_ hs
    rw [show (4:ℤ)^n=2^n*2^n by rw [← mul_pow]; norm_num, pow_two]
    exact dvd_sub (mul_dvd_mul hd hd) (mul_dvd_mul ht hd)
  obtain ⟨v,hv⟩ := hq
  have nz : v ≠ 0 := by intro hz; apply hn; rw [hv,hz,mul_zero]
  have hl : (4:ℤ)^n ≤ |b^2-T d*b+S d| := by
    rw [hv,abs_mul,abs_of_pos (by positivity : (0:ℤ)<4^n)]
    exact le_mul_of_one_le_right (by positivity) (show 1 ≤ |v| by
      have := abs_pos.mpr nz
      omega)
  exact_mod_cast hl

end PairDivisor

/-! ## Two integral traces of a shifted unit -/

namespace PairDivisor

/- Elementary symmetric functions of a quadratic polynomial on the three roots.
The two traces, and the norm of the unshifted unit, can be evaluated together. -/
set_option maxHeartbeats 800000 in
lemma symmetric_values {r s t : ℝ} (e₁ : r+s+t = 2)
    (e₂ : r*s+r*t+s*t = -4) (e₃ : r*s*t = -2) (p q m : ℝ) :
    let f (z : ℝ) := p+q*z+m*z^2
    f r + f s + f t = 3*p+2*q+12*m ∧
    f r * f s + f r * f t + f s * f t = 3*p^2+4*p*q+24*p*m-4*q^2-2*q*m+24*m^2 ∧
    f r * f s * f t = p^3+2*p^2*q+12*p^2*m-4*p*q^2-2*p*q*m+24*p*m^2-
      2*q^3-4*q^2*m+8*q*m^2+4*m^3 := by
  intro f
  let V (x y z : ℝ) :=
    (3*p+x*q+(x^2-2*y)*m,
     3*p^2+2*x*p*q+2*(x^2-2*y)*p*m+y*q^2+(x*y-3*z)*q*m+(y^2-2*x*z)*m^2,
     p^3 + p^2*q*x + p^2*m*(x^2-2*y) + p*q^2*y + p*q*m*(x*y-3*z) + p*m^2*(y^2-2*x*z) +
      q^3*z + q^2*m*z*x + q*m^2*z*y + m^3*z^2)
  have he : (f r + f s + f t, f r * f s + f r * f t + f s * f t, f r * f s * f t) =
      V (r+s+t) (r*s+r*t+s*t) (r*s*t) := by
    dsimp [V, f]
    simp only [Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  rw [e₁,e₂,e₃] at he
  dsimp [V] at he
  simp only [Prod.mk.injEq] at he
  rw [he.1,he.2.1,he.2.2]
  exact ⟨by ring, by ring, by ring⟩

lemma pair_cubic {r s t : ℝ} (e₁ : r+s+t = 2)
    (e₂ : r*s+r*t+s*t = -4) (e₃ : r*s*t = -2) :
    (r*s)^3 = -4*(r*s)^2+4*(r*s)+4 := by
  have b : (r*s)*(r*t)+(r*s)*(s*t)+(r*t)*(s*t) = -4 := by
    rw [show (r*s)*(r*t)+(r*s)*(s*t)+(r*t)*(s*t) = r*s*t*(r+s+t) by ring, e₁,e₃]
    norm_num
  have c : (r*s)*(r*t)*(s*t) = 4 := by
    rw [show (r*s)*(r*t)*(s*t) = (r*s*t)^2 by ring, e₃]
    norm_num
  linear_combination (r*s)^2*e₂ - (r*s)*b + c

lemma shifted {z : ℝ} (fz : z^3 = 2*z^2+4*z-2) (p q m : ℝ) :
    (p+q*z+m*z^2)*z = -2*m+(p+4*m)*z+(q+2*m)*z^2 := by
  linear_combination m*fz

set_option maxHeartbeats 900000 in
lemma trace_data (u v : Bool) {r s t : ℝ}
    (fr : r^3=2*r^2+4*r-2) (fs : s^3=2*s^2+4*s-2) (ft : t^3=2*t^2+4*t-2)
    (e₁ : r+s+t = 2) (e₂ : r*s+r*t+s*t = -4) (e₃ : r*s*t = -2) :
    let p : ℝ := if u=v then 1 else if u then -9 else 1
    let q : ℝ := if u=v then 0 else -3
    let m : ℝ := if u=v then 0 else if u then 2 else 1
    let a (z : ℝ) := p+q*z+m*z^2
    let L (z : ℝ) (n : ℕ) := a z * z^n
    let F (n : ℕ) := L r n + L s n + L t n
    let G (n : ℕ) := L r n * L s n + L r n * L t n + L s n * L t n
    (F 0,F 1,F 2) = (if u=v then (3,2,12) else if u then (-9,-2,6) else (9,-8,30)) ∧
    (G 0,G 1,G 2) = (if u=v then (3,-4,24) else if u then (-9,-10,-12) else (9,-46,216)) ∧
    |a r*a s*a t| = 1 := by
  intro p q m a L F G
  have j (b c d : ℝ) (n : ℕ)
      (h : ∀ z : ℝ, z^3=2*z^2+4*z-2 → L z n=b+c*z+d*z^2) :
      F n = 3*b+2*c+12*d ∧ G n = 3*b^2+4*b*c+24*b*d-4*c^2-2*c*d+24*d^2 := by
    dsimp only [F,G]
    rw [h r fr,h s fs,h t ft]
    exact ⟨(symmetric_values e₁ e₂ e₃ b c d).1,
      (symmetric_values e₁ e₂ e₃ b c d).2.1⟩
  have j0 := j p q m 0 (fun z _ => by simp [L,a])
  have j1 := j (-2*m) (p+4*m) (q+2*m) 1 (fun z hz => by
    simp only [L,a,pow_one]; exact shifted hz p q m)
  have j2 := j (-2*(q+2*m)) (-2*m+4*(q+2*m)) ((p+4*m)+2*(q+2*m)) 2 (fun z hz => by
    dsimp only [L,a]
    rw [show (p+q*z+m*z^2)*z^2 = (p+q*z+m*z^2)*z*z by ring, shifted hz, shifted hz])
  have hn : a r*a s*a t = _ := (symmetric_values e₁ e₂ e₃ p q m).2.2
  rw [j0.1,j0.2,j1.1,j1.2,j2.1,j2.2,hn]
  cases u <;> cases v <;> norm_num [p,q,m]

lemma lift_recurrence (F : ℕ → ℝ) (a b c x y z : ℤ)
    (rec : ∀ n, F (n+3) = a*F (n+2)+b*F (n+1)+c*F n)
    (ini : (F 0,F 1,F 2) = ((x : ℝ),(y : ℝ),(z : ℝ))) :
    ∃ T : ℕ → ℤ, (∀ n, (T n : ℝ) = F n) ∧ (T 0,T 1,T 2) = (x,y,z) ∧
      ∀ n, T (n+3) = a*T (n+2)+b*T (n+1)+c*T n := by
  simp only [Prod.mk.injEq] at ini
  have h (n : ℕ) : ∃ v : ℤ, (v : ℝ) = F n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 3
      · interval_cases n
        · exact ⟨x,ini.1.symm⟩
        · exact ⟨y,ini.2.1.symm⟩
        · exact ⟨z,ini.2.2.symm⟩
      obtain ⟨n,rfl⟩ : ∃ i, n=i+3 := ⟨n-3,by omega⟩
      obtain ⟨i,hi⟩ := ih n (by omega)
      obtain ⟨j,hj⟩ := ih (n+1) (by omega)
      obtain ⟨k,hk⟩ := ih (n+2) (by omega)
      refine ⟨a*k+b*j+c*i, ?_⟩
      push_cast
      rw [hi,hj,hk,rec]
  choose T ht using h
  refine ⟨T,ht,?_,?_⟩
  · simp only [Prod.mk.injEq]
    exact ⟨Int.cast_injective (ht 0 |>.trans ini.1),
      Int.cast_injective (ht 1 |>.trans ini.2.1), Int.cast_injective (ht 2 |>.trans ini.2.2)⟩
  · intro n
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [ht,ht,ht,ht,rec]

end PairDivisor

/-! ## An arithmetic lower bound for the norm -/

namespace PairDivisor

/- The conjugates of a shifted unit have integral trace and second trace. -/
set_option maxHeartbeats 1100000 in
lemma norm_lower (u v : Bool) {r s t : ℝ}
    (fr : r^3=2*r^2+4*r-2) (fs : s^3=2*s^2+4*s-2) (ft : t^3=2*t^2+4*t-2)
    (e₁ : r+s+t = 2) (e₂ : r*s+r*t+s*t = -4) (e₃ : r*s*t = -2)
    (X Y : ℕ → ℤ)
    (rx : ∀ n, X (n+3) = 2*X (n+2)+4*X (n+1)-2*X n)
    (ry : ∀ n, Y (n+3) = 2*Y (n+2)+4*Y (n+1)-2*Y n)
    (x0 : (X 0,X 1,X 2) = ((15620,48364,149028) : ℤ × ℤ × ℤ))
    (y0 : (Y 0,Y 1,Y 2) = ((19556,61552,188140) : ℤ × ℤ × ℤ))
    (i d : ℕ) (b : ℤ)
    (n : ℕ) (hi : n ≤ d/3) (hv : 2^n ∣ b)
    (hit : (if v then Y (i+d) else X (i+d)) = b * (if u then Y i else X i)) :
    let p : ℝ := if u=v then 1 else if u then -9 else 1
    let q : ℝ := if u=v then 0 else -3
    let m : ℝ := if u=v then 0 else if u then 2 else 1
    let a (z : ℝ) := p+q*z+m*z^2
    (b : ℝ)*4^n ≤ |((b:ℝ)-a r*r^d)*(b-a s*s^d)*(b-a t*t^d)| + 2^d := by
  intro p q m a
  let L (z : ℝ) (n : ℕ) := a z * z^n
  let F (n : ℕ) := L r n + L s n + L t n
  let G (n : ℕ) := L r n * L s n + L r n * L t n + L s n * L t n
  obtain ⟨hF,hG,ha⟩ := trace_data u v fr fs ft e₁ e₂ e₃
  let B : ℤ × ℤ × ℤ := (if u=v then (3,2,12) else if u then (-9,-2,6) else (9,-8,30))
  let C : ℤ × ℤ × ℤ := (if u=v then (3,-4,24) else if u then (-9,-10,-12) else (9,-46,216))
  have rf (n : ℕ) : F (n+3) = (↑(2:ℤ):ℝ)*F (n+2)+↑(4:ℤ)*F (n+1)+↑(-2:ℤ)*F n := by
    dsimp only [F,L]
    push_cast
    simp only [pow_add,pow_one,fr,fs,ft]
    ring
  have cm : (r*t)^3 = -4*(r*t)^2+4*(r*t)+4 :=
    pair_cubic (by linarith : r+t+s=2) (by linarith) (by linarith)
  have cl : (s*t)^3 = -4*(s*t)^2+4*(s*t)+4 :=
    pair_cubic (by linarith : s+t+r=2) (by linarith) (by linarith)
  have rg (n : ℕ) : G (n+3) = (↑(-4:ℤ):ℝ)*G (n+2)+↑(4:ℤ)*G (n+1)+↑(4:ℤ)*G n := by
    have h (k : ℕ) : G k = a r*a s*(r*s)^k + a r*a t*(r*t)^k + a s*a t*(s*t)^k := by
      dsimp only [G,L]
      rw [mul_pow,mul_pow,mul_pow]
      ring
    simp only [h,pow_add,pow_one,pair_cubic e₁ e₂ e₃,cm,cl]
    push_cast
    ring
  have ini : (F 0,F 1,F 2) = ((B.1 : ℝ),(B.2.1 : ℝ),(B.2.2 : ℝ)) := by
    refine hF.trans ?_
    cases u <;> cases v <;> norm_num [B]
  have inig : (G 0,G 1,G 2) = ((C.1 : ℝ),(C.2.1 : ℝ),(C.2.2 : ℝ)) := by
    refine hG.trans ?_
    cases u <;> cases v <;> norm_num [C]
  obtain ⟨T,ht,ti,rt⟩ := lift_recurrence F 2 4 (-2) _ _ _ rf ini
  obtain ⟨S,hs,si,rs⟩ := lift_recurrence G (-4) 4 4 _ _ _ rg inig
  have hn := not_quadratic u v X Y T S rx ry (fun n => by rw [rt]; ring) rs x0 y0 ti si i d b hit
  have hq := quadratic_bound T S (fun k => by rw [rt]; ring) rs b d n hi hv hn
  let W := ((b:ℝ)-a r*r^d)*(b-a s*s^d)*(b-a t*t^d)
  let H := a r*a s*a t*(r*s*t)^d
  have hh : |H| = 2^d := by
    dsimp only [H]
    rw [abs_mul,ha,one_mul,e₃,abs_pow,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have total : W+H = (b:ℝ)*(b^2 - ↑(T d)*b + S d) := by
    rw [ht,hs]
    dsimp only [W,H,F,G,L]
    rw [mul_pow,mul_pow]
    ring
  calc
    (b : ℝ)*4^n ≤ |(b : ℝ)| * 4^n := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |(b:ℝ)| * |(b:ℝ)^2 - ↑(T d)*b + S d| := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    _ = |W+H| := by rw [total,abs_mul]
    _ ≤ |W| + |H| := abs_add_le _ _
    _ = |W| + 2^d := by rw [hh]

end PairDivisor

/-! ## The leading terms and their errors -/

namespace PairDivisor

/-- Isolating the root near 3.086 leaves an error with growth factor at most r / 2.03.
The constant `A` is determined by the first three recurrence values. -/
theorem cubic_spectral_estimate (u : ℕ → ℝ) {r A M : ℝ}
    (hrlo : 3086 / 1000 ≤ r) (hrhi : r ≤ 3087 / 1000)
    (hroot : r ^ 3 = 2 * r ^ 2 + 4 * r - 2)
    (hrec : ∀ k, u (k + 3) = 2 * u (k + 2) + 4 * u (k + 1) - 2 * u k)
    (hA : (3 * r ^ 2 - 4 * r - 4) * A =
      u 2 - (2 - r) * u 1 + (r ^ 2 - 2 * r - 4) * u 0)
    (h0 : |u 0 - A| ≤ M) (h1 : |u 1 - A * r| ≤ M * (r / (203/100))) (k : ℕ) :
    |u k - A * r ^ k| ≤ M * (r / (203/100)) ^ k := by
  let g := r / (203/100)
  let v (k : ℕ) := u k - A * r ^ k
  let w (k : ℕ) := v (k + 2) - (2 - r) * v (k + 1) + (r ^ 2 - 2 * r - 4) * v k
  have hr : 0 ≤ r := by linarith
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hM : 0 ≤ M := (abs_nonneg _).trans h0
  have hP : 0 ≤ r - 2 := by linarith
  have hPneg : 2 - r ≤ 0 := by linarith
  have hQ : 0 ≤ 4 + 2 * r - r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hrhi hr]
  have hdom : (r - 2) * g + (4 + 2 * r - r ^ 2) ≤ g ^ 2 := by
    dsimp [g]
    nlinarith [mul_le_mul_of_nonneg_right hrlo hr]
  have vrec (j : ℕ) : v (j + 3) = 2 * v (j + 2) + 4 * v (j + 1) - 2 * v j := by
    simp only [v, hrec, pow_add, pow_one, hroot]
    ring
  have wzero : w 0 = 0 := by
    simp only [w, v, zero_add, pow_zero, pow_one, mul_one]
    linear_combination -hA
  have wstep (j : ℕ) : w (j + 1) = r * w j := by
    change v (j + 3) - (2 - r) * v (j + 2) + (r ^ 2 - 2 * r - 4) * v (j + 1) =
      r * (v (j + 2) - (2 - r) * v (j + 1) + (r ^ 2 - 2 * r - 4) * v j)
    rw [vrec]
    linear_combination -v j * hroot
  have wvanish (j : ℕ) : w j = 0 := by
    induction j with
    | zero => exact wzero
    | succ j ih => rw [wstep, ih, mul_zero]
  have vshort (j : ℕ) : v (j + 2) = (2 - r) * v (j + 1) + (4 + 2 * r - r ^ 2) * v j := by
    have h := wvanish j
    dsimp only [w] at h
    linear_combination h
  have hbounds (j : ℕ) : |v j| ≤ M * g ^ j ∧ |v (j + 1)| ≤ M * g ^ (j + 1) := by
    induction j with
    | zero => exact ⟨by simpa [v] using h0, by simpa [v, g] using h1⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      change |v (j + 2)| ≤ M * g ^ (j + 2)
      rw [vshort]
      calc
        |(2 - r) * v (j + 1) + (4 + 2 * r - r ^ 2) * v j| ≤
            |(2 - r) * v (j + 1)| + |(4 + 2 * r - r ^ 2) * v j| :=
          abs_add_le _ _
        _ = (r - 2) * |v (j + 1)| + (4 + 2 * r - r ^ 2) * |v j| := by
          simp only [abs_mul, abs_of_nonpos hPneg, abs_of_nonneg hQ, neg_sub]
        _ ≤ (r - 2) * (M * g ^ (j + 1)) + (4 + 2 * r - r ^ 2) * (M * g ^ j) :=
          add_le_add (mul_le_mul_of_nonneg_left ih.2 hP) (mul_le_mul_of_nonneg_left ih.1 hQ)
        _ = (M * g ^ j) * ((r - 2) * g + (4 + 2 * r - r ^ 2)) := by
          rw [pow_succ g j]
          ring
        _ ≤ (M * g ^ j) * g ^ 2 := mul_le_mul_of_nonneg_left hdom (by positivity)
        _ = M * g ^ (j + 2) := by rw [pow_add]; ring
  exact (hbounds k).1

theorem exists_spectral_root :
    ∃ r : ℝ, 3086130 / 1000000 ≤ r ∧ r ≤ 3086131 / 1000000 ∧
      r ^ 3 = 2 * r ^ 2 + 4 * r - 2 := by
  let f (z : ℝ) := z ^ 3 - 2 * z ^ 2 - 4 * z + 2
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hend : (0 : ℝ) ∈ Set.Icc (f (3086130 / 1000000)) (f (3086131 / 1000000)) := by
    norm_num [Set.mem_Icc, f]
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc (by norm_num) hcont.continuousOn hend
  exact ⟨r, hr.1, hr.2, by dsimp [f] at hfr; linarith⟩

theorem cubic_x_profile (u : ℕ → ℝ) {r : ℝ}
    (hrlo : 3086130 / 1000000 ≤ r) (hrhi : r ≤ 3086131 / 1000000)
    (hroot : r ^ 3 = 2 * r ^ 2 + 4 * r - 2)
    (hrec : ∀ k, u (k + 3) = 2 * u (k + 2) + 4 * u (k + 1) - 2 * u k)
    (h0 : u 0 = 15620) (h1 : u 1 = 48364) (h2 : u 2 = 149028) :
    let A := (149028 - (2 - r) * 48364 + (r ^ 2 - 2 * r - 4) * 15620) /
      (3 * r ^ 2 - 4 * r - 4)
    15655 < A ∧ A < 15656 ∧ ∀ k : ℕ, |u k - A * r ^ k| ≤ 262 * (r / (203/100)) ^ k := by
  let D := 3 * r ^ 2 - 4 * r - 4
  let N := 149028 - (2 - r) * 48364 + (r ^ 2 - 2 * r - 4) * 15620
  let A := N / D
  have hr : 0 < r := by linarith
  have hslo : ((3086130 / 1000000 : ℝ) ^ 2) ≤ r ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hrlo 2
  have hshi : r ^ 2 ≤ ((3086131 / 1000000 : ℝ) ^ 2) :=
    pow_le_pow_left₀ hr.le hrhi 2
  have hD : 0 < D := by dsimp [D]; nlinarith only [hrhi, hslo]
  have hAlo : 15655 < A := (lt_div_iff₀ hD).mpr (by
    dsimp [D, N]; nlinarith only [hrlo, hrhi, hslo, hshi])
  have hAhi : A < 15656 := (div_lt_iff₀ hD).mpr (by
    dsimp [D, N]; nlinarith only [hrlo, hrhi, hslo, hshi])
  have hA : D * A = u 2 - (2 - r) * u 1 + (r ^ 2 - 2 * r - 4) * u 0 := by
    change D * (N / D) = _
    rw [mul_comm, div_mul_cancel₀ _ hD.ne', h0, h1, h2]
  have hprodLo : (15655 : ℝ) * (3086130 / 1000000) ≤ A * r :=
    (mul_le_mul_of_nonneg_left hrlo (by norm_num)).trans (mul_le_mul_of_nonneg_right hAlo.le hr.le)
  have hprodHi : A * r ≤ (15656 : ℝ) * (3086131 / 1000000) :=
    (mul_le_mul_of_nonneg_right hAhi.le hr.le).trans (mul_le_mul_of_nonneg_left hrhi (by norm_num))
  have hbase0 : |u 0 - A| ≤ 37 := by
    rw [h0, abs_le]
    constructor <;> linarith only [hAlo, hAhi]
  have hbase1 : |u 1 - A * r| ≤ 37 * (r / (203/100)) := by
    rw [h1, abs_le]
    constructor <;> linarith only [hprodLo, hprodHi, hrlo]
  refine ⟨hAlo,hAhi,fun k => ?_⟩
  have herr := cubic_spectral_estimate u (by linarith : 3086 / 1000 ≤ r)
    (by linarith) hroot hrec hA hbase0 hbase1 k
  exact herr.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem cubic_y_profile (u : ℕ → ℝ) {r : ℝ}
    (hrlo : 3086130 / 1000000 ≤ r) (hrhi : r ≤ 3086131 / 1000000)
    (hroot : r ^ 3 = 2 * r ^ 2 + 4 * r - 2)
    (hrec : ∀ k, u (k + 3) = 2 * u (k + 2) + 4 * u (k + 1) - 2 * u k)
    (h0 : u 0 = 19556) (h1 : u 1 = 61552) (h2 : u 2 = 188140) :
    let A := (188140 - (2 - r) * 61552 + (r ^ 2 - 2 * r - 4) * 19556) /
      (3 * r ^ 2 - 4 * r - 4)
    19816 < A ∧ A < 19817 ∧ ∀ k : ℕ, |u k - A * r ^ k| ≤ 262 * (r / (203/100)) ^ k := by
  let D := 3 * r ^ 2 - 4 * r - 4
  let N := 188140 - (2 - r) * 61552 + (r ^ 2 - 2 * r - 4) * 19556
  let A := N / D
  have hr : 0 < r := by linarith
  have hslo : ((3086130 / 1000000 : ℝ) ^ 2) ≤ r ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hrlo 2
  have hshi : r ^ 2 ≤ ((3086131 / 1000000 : ℝ) ^ 2) :=
    pow_le_pow_left₀ hr.le hrhi 2
  have hD : 0 < D := by dsimp [D]; nlinarith only [hrhi, hslo]
  have hAlo : 19816 < A := (lt_div_iff₀ hD).mpr (by
    dsimp [D, N]; nlinarith only [hrlo, hrhi, hslo, hshi])
  have hAhi : A < 19817 := (div_lt_iff₀ hD).mpr (by
    dsimp [D, N]; nlinarith only [hrlo, hrhi, hslo, hshi])
  have hA : D * A = u 2 - (2 - r) * u 1 + (r ^ 2 - 2 * r - 4) * u 0 := by
    change D * (N / D) = _
    rw [mul_comm, div_mul_cancel₀ _ hD.ne', h0, h1, h2]
  have hprodLo : (19816 : ℝ) * (3086130 / 1000000) ≤ A * r :=
    (mul_le_mul_of_nonneg_left hrlo (by norm_num)).trans (mul_le_mul_of_nonneg_right hAlo.le hr.le)
  have hprodHi : A * r ≤ (19817 : ℝ) * (3086131 / 1000000) :=
    (mul_le_mul_of_nonneg_right hAhi.le hr.le).trans (mul_le_mul_of_nonneg_left hrhi (by norm_num))
  have hbase0 : |u 0 - A| ≤ 262 := by
    rw [h0, abs_le]
    constructor <;> linarith only [hAlo, hAhi]
  have hbase1 : |u 1 - A * r| ≤ 262 * (r / (203/100)) := by
    rw [h1, abs_le]
    constructor <;> linarith only [hprodLo, hprodHi, hrlo]
  refine ⟨hAlo,hAhi,fun k => ?_⟩
  have herr := cubic_spectral_estimate u (by linarith : 3086 / 1000 ≤ r)
    (by linarith) hroot hrec hA hbase0 hbase1 k
  exact herr

lemma negative_root :
    ∃ s : ℝ, -15142 / 10000 ≤ s ∧ s ≤ -15141 / 10000 ∧
      s ^ 3 = 2 * s ^ 2 + 4 * s - 2 := by
  let f (z : ℝ) := z ^ 3 - 2 * z ^ 2 - 4 * z + 2
  have hc : Continuous f := by dsimp [f]; fun_prop
  have h : (0 : ℝ) ∈ Set.Icc (f (-15142 / 10000)) (f (-15141 / 10000)) := by
    norm_num [Set.mem_Icc, f]
  obtain ⟨s, hs, hf⟩ := intermediate_value_Icc (by norm_num) hc.continuousOn h
  exact ⟨s, hs.1, hs.2, by dsimp [f] at hf; linarith⟩

variable {r s t : ℝ}

lemma complete_roots (hr : 3 ≤ r) (hu : r ≤ 4) (fr : r^3 = 2*r^2 + 4*r - 2) :
    ∃ s t : ℝ, r ^ 3 = 2 * r ^ 2 + 4 * r - 2 ∧
      s ^ 3 = 2 * s ^ 2 + 4 * s - 2 ∧ t ^ 3 = 2 * t ^ 2 + 4 * t - 2 ∧
      r+s+t = 2 ∧ r*s+r*t+s*t = -4 ∧ r*s*t = -2 ∧ |s| ≤ 2 ∧ |t| ≤ 2 := by
  obtain ⟨s, sl, su, fs⟩ := negative_root
  let t := 2 - r - s
  have e1 : r + s + t = 2 := by dsimp [t]; ring
  have p : (r - s)*(r^2 + r*s + s^2 - 2*(r+s) - 4) = 0 := by
    linear_combination fr - fs
  have e := (mul_eq_zero.mp p).resolve_left (by linarith)
  have e2 : r*s + r*t + s*t = -4 := by
    dsimp [t]
    linear_combination -e
  have e3 : r*s*t = -2 := by
    dsimp [t]
    linear_combination fr - r * e
  have ft : t^3 = 2*t^2 + 4*t - 2 := by
    linear_combination t^2 * e1 - t * e2 + e3
  exact ⟨s,t,fr,fs,ft,e1,e2,e3,abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

end PairDivisor

/-! ## Archimedean estimates -/

namespace PairDivisor

/- Archimedean control. The quotient has a very small first conjugate
error, and each other error is at most twice the growth over the gap. -/
lemma approx_data {r A : ℝ} {F : ℕ → ℝ}
    (hr : 3 ≤ r) (ha : 15655 ≤ A) (hb : A ≤ 19817)
    (hd : ∀ n, |F n - A*r^n| ≤ 262 * (r/(203/100))^n) (n : ℕ) :
    15000*r^n < F n ∧ F n < 21000*r^n ∧
      |F n - A*r^n| *(203/100)^n ≤ 262*r^n := by
  have hr0 : 0 < r := by linarith
  have h := (hd n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show r/(203/100) ≤ r by linarith) n) (by norm_num))
  have lo := mul_le_mul_of_nonneg_right ha (pow_nonneg hr0.le n)
  have hi := mul_le_mul_of_nonneg_right hb (pow_nonneg hr0.le n)
  obtain ⟨l,u⟩ := abs_le.mp h
  have p := pow_pos hr0 n
  refine ⟨by linarith, by linarith, ?_⟩
  apply (le_div_iff₀ (by positivity : 0 < (203/100:ℝ)^n)).mp
  rw [mul_div_assoc,← div_pow]
  exact hd n

lemma compare_quotient {r A B b a : ℝ} {i d : ℕ} {F G : ℝ}
    (hr : 3 ≤ r) (ha : 15655 ≤ A) (hu : B = a*A)
    (hf : 15000*r^i < F ∧ F < 21000*r^i ∧
      |F - A*r^i| *(203/100)^i ≤ 262*r^i)
    (hg : 15000*r^(i+d) < G ∧ G < 21000*r^(i+d) ∧
      |G - B*r^(i+d)| *(203/100)^(i+d) ≤ 262*r^(i+d)) (e : G = b*F) :
    5*r^d ≤ 7*b ∧ 5*b ≤ 7*r^d ∧
      |b-a*r^d| *(203/100)^i*20 ≤ r^d := by
  have hr0 : 0 < r := by linarith
  have pi := pow_pos hr0 i
  have pd := pow_pos hr0 d
  have fp : 0 < F := lt_trans (by positivity) hf.1
  have bp : 0 < b := pos_of_mul_pos_left (show 0 < b*F by
    rw [← e]; exact lt_trans (by positivity) hg.1) fp.le
  rw [pow_add r] at hg
  have bl : 5*r^d ≤ 7*b := by
    apply le_of_mul_le_mul_right _ pi
    linarith only [e,hg.1,mul_le_mul_of_nonneg_left hf.2.1.le bp.le]
  have bu : 5*b ≤ 7*r^d := by
    apply le_of_mul_le_mul_right _ pi
    linarith only [e,hg.2.1,mul_le_mul_of_nonneg_left hf.1.le bp.le]
  refine ⟨bl,bu,?_⟩
  have hG : |G-B*(r^i*r^d)| *(203/100)^i ≤ 262*(r^i*r^d) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (Nat.le_add_right i d)) (abs_nonneg _)).trans hg.2.2
  have hF : b*|F-A*r^i| *(203/100)^i ≤ 262*b*r^i := by
    linarith only [mul_le_mul_of_nonneg_left hf.2.2 bp.le]
  have e' : (b-a*r^d)*(A*r^i) = (G-B*(r^i*r^d))-b*(F-A*r^i) := by
    rw [e,hu]
    ring
  have ap : 0 < A := by linarith
  have he := abs_add_le (G-B*(r^i*r^d)) (-(b*(F-A*r^i)))
  rw [← sub_eq_add_neg,abs_neg] at he
  rw [← e',abs_mul,abs_of_pos (mul_pos ap pi),abs_mul,abs_of_pos bp] at he
  have he' := mul_le_mul_of_nonneg_right he (pow_nonneg (by norm_num : (0:ℝ) ≤ 203/100) i)
  apply le_of_mul_le_mul_right _ pi
  have ll := mul_le_mul_of_nonneg_left ha
    (show 0 ≤ |b-a*r^d| *(203/100)^i*r^i by positivity)
  linarith only [ll,he',hG,hF,mul_le_mul_of_nonneg_right bu pi.le,mul_pos pi pd]

lemma small_conjugates (r : ℝ) (hr : 3 ≤ r) (d : ℕ) (hd : 11 ≤ d) :
    64*2^d ≤ r^d := by
  obtain ⟨k,rfl⟩ : ∃ k, d=11+k := ⟨d-11, by omega⟩
  rw [pow_add,pow_add,← mul_assoc]
  exact mul_le_mul ((show 64*(2:ℝ)^11 ≤ (3:ℝ)^11 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hr _))
    (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by positivity) (by positivity)

lemma bound_other {r b z c : ℝ} {d : ℕ} (hz : |z| ≤ 2) (hc : |c| ≤ 32)
    (bp : 0 ≤ b) (bu : 5*b ≤ 7*r^d) (hd : 64*2^d ≤ r^d) :
    |b-c*z^d| ≤ 2*r^d := by
  have u := abs_add_le b (-(c*z^d))
  rw [← sub_eq_add_neg,abs_neg] at u
  rw [abs_of_nonneg bp,abs_mul,abs_pow] at u
  linarith only [u,mul_le_mul hc (pow_le_pow_left₀ (abs_nonneg z) hz d)
    (by positivity) (by norm_num : (0:ℝ) ≤ 32),hd,bu,bp]

lemma small_unit (u v : Bool) {z : ℝ} (hz : |z| ≤ 2) :
    let p : ℝ := if u=v then 1 else if u then -9 else 1
    let q : ℝ := if u=v then 0 else -3
    let m : ℝ := if u=v then 0 else if u then 2 else 1
    let a (z : ℝ) := p+q*z+m*z^2
    |a z| ≤ 32 := by
  intro p q m a
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have hi := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs] at hi
  cases u <;> cases v <;> norm_num [a,p,q,m] <;>
    rw [abs_le] <;> constructor <;> nlinarith

lemma scaled_gap {x y z b R D E W : ℝ}
    (hr : 0 < R) (hp : 0 < E) (hw : 1 ≤ W)
    (hb : 5*R ≤ 7*b) (hd : 64*D ≤ R)
    (hx : |x| * E * 20 ≤ R) (hy : |y| ≤ 2*R) (hz : |z| ≤ 2*R)
    (hl : b*W ≤ |x*y*z| + D) :
    E*W*(203/100) < R^2 := by
  have h₁ : R*W*2 < |x*y*z| * 3 := by
    linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ W by linarith),hd,hl,hr,
      mul_le_mul_of_nonneg_left hw hr.le]
  have h₂ : |x*y*z| * E * 20 ≤ R*(2*R)*(2*R) := by
    rw [abs_mul,abs_mul]
    calc
      _ = |x| * E * 20 * |y| * |z| := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hr.le) hz
        (abs_nonneg _) (by positivity)
  apply lt_of_mul_lt_mul_left _ hr.le
  linarith only [h₂,mul_lt_mul_of_pos_right h₁ hp,mul_pos (mul_pos hr (by linarith : 0<W)) hp]

lemma quotient_exponent {r b : ℝ} {n d : ℕ}
    (hr : 3 ≤ r) (hb : 5*r^d ≤ 7*b) (hw : b ≤ r^(19+6*n)) :
    (d-20)/6 ≤ n := by
  have hp : 0 < r := by linarith
  have le : d < 19+6*n+1 := by
    by_contra! no
    have hi := pow_le_pow_right₀ (by linarith : 1 ≤ r) no
    rw [pow_succ] at hi
    linarith only [hb,hw,hi,mul_le_mul_of_nonneg_left hr (pow_nonneg hp.le (19+6*n)),
      pow_pos hp (19+6*n)]
  omega

lemma central_gap {r : ℝ} {i d n : ℕ} (hr : 3 ≤ r) (hu : r ≤ 3087/1000)
    (hd : 67 ≤ d) (hn : (d-20)/6 ≤ n)
    (h : (203/100 : ℝ)^i*4^n*(203/100) < (r^d)^2) :
    i+1 < 3*d := by
  have h₀ : 0 < r := by linarith
  have w : (r^2)^5 ≤ 2*((203/100 : ℝ)^3)^5 := by
    rw [← pow_mul]
    exact (pow_le_pow_left₀ h₀.le hu _).trans (by norm_num)
  by_contra! hw
  have a := pow_lt_pow_left₀ h (by positivity) (by decide : (5:ℕ) ≠ 0)
  apply a.not_ge
  calc
    ((r^d)^2)^5 = ((r^2)^5)^d := by
      simp only [← pow_mul]
      congr 1
      ring
    _ ≤ (2*((203/100 : ℝ)^3)^5)^d := pow_le_pow_left₀ (by positivity) w _
    _ ≤ _ := by
      rw [mul_pow,show (203/100 : ℝ)^i*4^n*(203/100) = 4^n*(203/100)^(i+1) by
        rw [pow_succ];ring,mul_pow]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      · simp only [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)

end PairDivisor

/-! ## Powers of two in a product -/

namespace PairDivisor

open Finset

lemma pay_for_terms (T : Finset ℕ) (C : ℕ → ℕ) (r : ℝ) (hr : 3 ≤ r)
    (pay : ∀ t ∈ T, ∃ n : ℕ, 2^n ∣ t ∧ (t:ℝ) ≤ C t * r^(6*n)) :
    ∃ n : ℕ, 2^n ∣ (∏ t ∈ T, t) ∧
      (↑(∏ t ∈ T, t) : ℝ) ≤ (↑(∏ t ∈ T, C t) : ℝ)*r^(6*n) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x U hx ih =>
    obtain ⟨m,hm,hxw⟩ := pay x (mem_insert_self _ _)
    obtain ⟨n,hn,hu⟩ := ih (fun y hy => pay y (mem_insert_of_mem hy))
    refine ⟨m+n,?_,?_⟩
    · rw [prod_insert hx,pow_add]
      exact mul_dvd_mul hm hn
    · rw [prod_insert hx,prod_insert hx,Nat.cast_mul,Nat.cast_mul,mul_add,pow_add]
      apply (mul_le_mul hxw hu (by positivity) (by positivity)).trans
      exact le_of_eq (by ring)

/- c is a small integer compensation for a seed. For every possible
seed subset the product of compensations is at most 3^19. -/
lemma product_exponent (S : Finset ℕ) (r : ℝ) (hr : 3 ≤ r)
    (hS :
      let w (x : ℕ) := if 4 ∣ x then 2 else if 2 ∣ x then 1 else 0
      let c (x : ℕ) := if 4 ∣ x then 1 else if 2 ∣ x then if x ≤ 729 then 1 else 10 else x
      (0 < ∏ t ∈ S, c t) ∧ (∏ t ∈ S, c t) ≤ 3^19 ∧
      ∀ t ∈ S, 2^(w t) ∣ t ∧ t ≤ c t * 3^(6*w t))
    (U : Finset ℕ)
    (hU : ∀ t ∈ U, t ∉ S → ∃ n : ℕ, 2^n ∣ t ∧ (t:ℝ) ≤ r^(6*n)) :
    ∃ n : ℕ, 2^n ∣ (∏ t ∈ U, t) ∧ (↑(∏ t ∈ U, t):ℝ) ≤ r^(19+6*n) := by
  let w (x : ℕ) : ℕ := if 4 ∣ x then 2 else if 2 ∣ x then 1 else 0
  let c (x : ℕ) : ℕ := if 4 ∣ x then 1 else if 2 ∣ x then if x ≤ 729 then 1 else 10 else x
  let C (x : ℕ) := if x ∈ S then c x else 1
  have hm : (∏ t ∈ U, C t) ≤ 3^19 := by
    rw [show (∏ t ∈ U, C t) = ∏ t ∈ U.filter (fun t => t ∈ S), c t by
      rw [prod_filter]]
    exact (Nat.le_of_dvd hS.1 (prod_dvd_prod_of_subset _ _ c
      (fun t h => (mem_filter.mp h).2))).trans hS.2.1
  have hx (t : ℕ) (ht : t ∈ U) : ∃ n : ℕ, 2^n ∣ t ∧ (t:ℝ) ≤ C t*r^(6*n) := by
    by_cases hs : t ∈ S
    · refine ⟨w t, (hS.2.2 t hs).1,?_⟩
      dsimp only [C]
      rw [if_pos hs]
      calc
        (t : ℝ) ≤ (c t:ℝ)*3^(6*w t) := by exact_mod_cast (hS.2.2 t hs).2
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr _) (by positivity)
    · obtain ⟨n,hv,hl⟩ := hU t ht hs
      exact ⟨n,hv,by simpa [C,hs] using hl⟩
  obtain ⟨n,hv,hl⟩ := pay_for_terms U C r hr hx
  refine ⟨n,hv,hl.trans ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right ((show (↑(∏ t ∈ U, C t) : ℝ) ≤ 3^19 by
    exact_mod_cast hm).trans (pow_le_pow_left₀ (by norm_num) hr _)) (by positivity)

lemma weight_bound {r : ℝ} (hr : 3 ≤ r) {Z : ℕ → ℕ}
    (h : ∀ n, (Z (n+3) : ℤ) = 2*Z (n+2)+4*Z (n+1)-2*Z n)
    (ini : 4 ∣ Z 0 ∧ 4 ∣ Z 1 ∧ 4 ∣ Z 2) (i : ℕ) (hi : (Z i:ℝ) < 21000*r^i) :
    ∃ n : ℕ, 2^n ∣ Z i ∧ (Z i:ℝ) ≤ r^(6*n) := by
  refine ⟨i/3+2,factor_twos Z h ini i, hi.le.trans ?_⟩
  have hl : 21000 ≤ r^10 :=
    (show (21000:ℝ) ≤ 3^10 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hr _)
  calc
    _ ≤ r^10*r^i := mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)

end PairDivisor

/-! ## The index of a factor in a subset product -/

namespace PairDivisor

/- The ratios of the leading coefficients are units in the cubic order. -/
lemma leading_ratio (u v : Bool) {r : ℝ} (fr : r^3 = 2*r^2+4*r-2) :
    let D := 3*r^2 - 4*r - 4
    let P := (149028 - (2-r)*48364 + (r^2-2*r-4)*15620) / D
    let Q := (188140 - (2-r)*61552 + (r^2-2*r-4)*19556) / D
    let C (j : Bool) := if j then Q else P
    let p : ℝ := if u=v then 1 else if u then -9 else 1
    let q : ℝ := if u=v then 0 else -3
    let m : ℝ := if u=v then 0 else if u then 2 else 1
    let a (z : ℝ) := p+q*z+m*z^2
    C v = a r * C u := by
  intro D P Q C p q m a
  cases u <;> cases v <;> norm_num [C,a,p,q,m]
  · dsimp only [Q,P]
    rw [← mul_div_assoc]
    congr 1
    linear_combination (-15620*r-1504)*fr
  · dsimp only [Q,P]
    rw [← mul_div_assoc]
    congr 1
    linear_combination (-39112*r-64436)*fr

lemma profiles (X Y : ℕ → ℕ)
    (rx : ∀ n, (X (n+3) : ℤ) = 2*X (n+2)+4*X (n+1)-2*X n)
    (ry : ∀ n, (Y (n+3) : ℤ) = 2*Y (n+2)+4*Y (n+1)-2*Y n)
    (x0 : X 0 = 15620) (x1 : X 1 = 48364) (x2 : X 2 = 149028)
    (y0 : Y 0 = 19556) (y1 : Y 1 = 61552) (y2 : Y 2 = 188140)
    {r : ℝ} (hl : 3086130/1000000 ≤ r) (hu : r ≤ 3086131/1000000)
    (fr : r^3 = 2*r^2+4*r-2) :
    let D := 3*r^2 - 4*r - 4
    let P := (149028 - (2-r)*48364 + (r^2-2*r-4)*15620) / D
    let Q := (188140 - (2-r)*61552 + (r^2-2*r-4)*19556) / D
    let C (j : Bool) := if j then Q else P
    let Z (j : Bool) (n : ℕ) : ℕ := if j then Y n else X n
    ∀ j : Bool, 15655 ≤ C j ∧ C j ≤ 19817 ∧
      ∀ k, |(Z j k : ℝ) - C j * r^k| ≤ 262*(r/(203/100))^k := by
  intro D P Q C Z j
  cases j
  · have hx (n : ℕ) : (X (n+3) : ℝ) = 2*X (n+2)+4*X (n+1)-2*X n := by
      exact_mod_cast rx n
    obtain ⟨lo,hi,he⟩ := cubic_x_profile (fun n => (X n : ℝ)) hl hu fr hx
      (by exact_mod_cast x0) (by exact_mod_cast x1) (by exact_mod_cast x2)
    exact ⟨lo.le, hi.le.trans (by norm_num), he⟩
  · have hy (n : ℕ) : (Y (n+3) : ℝ) = 2*Y (n+2)+4*Y (n+1)-2*Y n := by
      exact_mod_cast ry n
    obtain ⟨lo,hi,he⟩ := cubic_y_profile (fun n => (Y n : ℝ)) hl hu fr hy
      (by exact_mod_cast y0) (by exact_mod_cast y1) (by exact_mod_cast y2)
    exact ⟨le_trans (by norm_num) lo.le,hi.le,he⟩

/- An earlier factor in an actual product has index less than three
quarters of the target index. Here U contains all the other factors. -/
set_option maxHeartbeats 1200000 in
lemma product_gap (X Y : ℕ → ℕ)
    (rx : ∀ n, (X (n+3) : ℤ) = 2*X (n+2)+4*X (n+1)-2*X n)
    (ry : ∀ n, (Y (n+3) : ℤ) = 2*Y (n+2)+4*Y (n+1)-2*Y n)
    (x0 : X 0 = 15620) (x1 : X 1 = 48364) (x2 : X 2 = 149028)
    (y0 : Y 0 = 19556) (y1 : Y 1 = 61552) (y2 : Y 2 = 188140)
    (S : Finset ℕ)
    (hS :
      let w (x : ℕ) := if 4 ∣ x then 2 else if 2 ∣ x then 1 else 0
      let c (x : ℕ) := if 4 ∣ x then 1 else if 2 ∣ x then if x ≤ 729 then 1 else 10 else x
      (0 < ∏ t ∈ S, c t) ∧ (∏ t ∈ S, c t) ≤ 3^19 ∧
      ∀ t ∈ S, 2^(w t) ∣ t ∧ t ≤ c t * 3^(6*w t))
    (u v : Bool) (i k : ℕ) (hd : i+67 ≤ k)
    (U : Finset ℕ) (terms : ∀ t ∈ U, t ∉ S → ∃ j, t=X j ∨ t=Y j)
    (hb : (if v then Y k else X k) = (if u then Y i else X i)*(∏ t ∈ U, t)) :
    4*i+1 < 3*k := by
  obtain ⟨d,rfl⟩ : ∃ d, k=i+d := ⟨k-i, by omega⟩
  obtain ⟨r,hl,hu,fr⟩ := exists_spectral_root
  have hr : 3 ≤ r := by linarith
  obtain ⟨s,t,_,fs,ft,e₁,e₂,e₃,h₁,h₂⟩ := complete_roots hr (by linarith) fr
  let D := 3*r^2 - 4*r - 4
  let P := (149028 - (2-r)*48364 + (r^2-2*r-4)*15620) / D
  let Q := (188140 - (2-r)*61552 + (r^2-2*r-4)*19556) / D
  let C (j : Bool) := if j then Q else P
  let p : ℝ := if u=v then 1 else if u then -9 else 1
  let q : ℝ := if u=v then 0 else -3
  let m : ℝ := if u=v then 0 else if u then 2 else 1
  let a (z : ℝ) := p+q*z+m*z^2
  let Z (j : Bool) (n : ℕ) : ℕ := if j then Y n else X n
  have prof := profiles X Y rx ry x0 x1 x2 y0 y1 y2 hl hu fr
  have mdata (j : Bool) (n : ℕ) := approx_data (A := C j) (F := fun w => (Z j w : ℝ))
    hr (prof j).1 (prof j).2.1 (prof j).2.2 n
  let b : ℕ := ∏ t ∈ U, t
  have he : (Z v (i+d) : ℝ) = b*(Z u i : ℝ) := by
    exact_mod_cast (show Z v (i+d) = b*Z u i by rw [mul_comm]; exact hb)
  obtain ⟨bl,bu,hx⟩ := compare_quotient (a := a r) hr (prof u).1
    (leading_ratio u v fr) (mdata u i) (mdata v (i+d)) he
  have hw (z : ℕ) (hz : z ∈ U) (hs : z ∉ S) :
      ∃ n : ℕ, 2^n ∣ z ∧ (z:ℝ) ≤ r^(6*n) := by
    obtain ⟨j,hj⟩ := terms z hz hs
    rcases hj with rfl | rfl
    · exact weight_bound hr rx (by norm_num [x0,x1,x2]) j (mdata false j).2.1
    · exact weight_bound hr ry (by norm_num [y0,y1,y2]) j (mdata true j).2.1
  obtain ⟨l,dv,up⟩ := product_exponent S r hr hS U hw
  let n := (d-20)/6
  have nle : n ≤ l := quotient_exponent hr bl up
  have qv : 2^n ∣ b := dvd_trans (pow_dvd_pow _ nle) dv
  have hlower : (b:ℝ)*4^n ≤ |((b:ℝ)-a r*r^d)*(b-a s*s^d)*(b-a t*t^d)| + 2^d := by
    apply norm_lower u v fr fs ft e₁ e₂ e₃ (fun z => (X z : ℤ)) (fun z => (Y z : ℤ))
      rx ry (by simp [x0,x1,x2]) (by simp [y0,y1,y2]) i d (b:ℤ)
      n (by dsimp [n]; omega) (by exact_mod_cast qv)
    have hb' : Z v (i+d) = b*Z u i := by exact_mod_cast he
    cases u <;> cases v <;> simp only [Z,Bool.false_eq_true,if_true,if_false] at hb' ⊢ <;>
      exact_mod_cast hb'
  have sm := small_conjugates r hr d (by omega)
  have hy := bound_other (c := a s) h₁ (small_unit u v h₁) (by positivity) bu sm
  have hz := bound_other (c := a t) h₂ (small_unit u v h₂) (by positivity) bu sm
  have h := scaled_gap (by positivity) (by positivity) (one_le_pow₀ (by norm_num))
    bl sm hx hy hz hlower
  have := central_gap hr (by linarith) (by omega) (le_refl n) h
  omega

end PairDivisor

/-! ## Products of prefixes -/

namespace PairDivisor

open Finset

/-- A positive nondecreasing triple propagates under the cubic recurrence. -/
theorem positive (f : ℕ → ℤ) (s : ℕ)
    (recf : ∀ i, f (i+3) = 2 * f (i+2) + 4 * f (i+1) - 2 * f i)
    (base : 0 < f s ∧ f s ≤ f (s+1) ∧ f (s+1) ≤ f (s+2)) :
    ∀ i, s ≤ i → 0 < f i := by
  intro i hi
  suffices 0 < f i ∧ f i ≤ f (i+1) ∧ f (i+1) ≤ f (i+2) from this.1
  induction hi with
  | refl => exact base
  | @step i _ ih =>
    change 0 < f (i+1) ∧ f (i+1) ≤ f (i+2) ∧ f (i+2) ≤ f (i+3)
    have := recf i
    omega

/-- Apply the one-variable test to a row and two row differences, then to every
column. This certifies the whole quadrant from a three-by-three square. -/
theorem quadrant (f : ℕ → ℕ → ℤ) (s : ℕ)
    (rows : ∀ i j, f i (j+3) = 2 * f i (j+2) + 4 * f i (j+1) - 2 * f i j)
    (cols : ∀ i j, f (i+3) j = 2 * f (i+2) j + 4 * f (i+1) j - 2 * f i j)
    (base :
      let good := fun g : ℕ → ℤ => 0 < g s ∧ g s ≤ g (s+1) ∧ g (s+1) ≤ g (s+2)
      good (f s) ∧ good (fun j => f (s+1) j - f s j) ∧
        good (fun j => f (s+2) j - f (s+1) j)) :
    ∀ i j, s ≤ i → s ≤ j → 0 < f i j := by
  intro i j hi hj
  have diff (a b : ℕ) (k : ℕ) :
      f a (k+3) - f b (k+3) =
        2 * (f a (k+2) - f b (k+2)) + 4 * (f a (k+1) - f b (k+1)) - 2 * (f a k - f b k) := by
    rw [rows, rows b]; ring
  have h₀ := positive _ s (rows s) base.1 j hj
  have h₁ := positive (fun k => f (s+1) k - f s k) s (diff _ _) base.2.1 j hj
  have h₂ := positive (fun k => f (s+2) k - f (s+1) k) s (diff _ _) base.2.2 j hj
  exact positive (fun k => f k j) s (fun k => cols k j) (by omega) i hi

/-- Two consecutive integer multiples bracket a shifted sequence forever if
both margins pass the positivity test. -/
theorem no_dvd (a b : ℕ → ℕ) (d : ℕ)
    (ra : ∀ i, (a (i+3) : ℤ) = 2 * a (i+2) + 4 * a (i+1) - 2 * a i)
    (rb : ∀ i, (b (i+3) : ℤ) = 2 * b (i+2) + 4 * b (i+1) - 2 * b i)
    (base :
      let m := b (103+d) / a 103
      let good := fun g : ℕ → ℤ => 0 < g 103 ∧ g 103 ≤ g 104 ∧ g 104 ≤ g 105
      good (fun i => (b (i+d) : ℤ) - m * (a i : ℤ)) ∧
      good (fun i => ((m : ℤ)+1) * a i - b (i+d)) ∧
      ∀ i : Fin 103, ¬ a i.val ∣ b (i.val+d)) :
    ∀ i, ¬ a i ∣ b (i+d) := by
  intro i
  by_cases hi : 103 ≤ i
  · let m := b (103+d) / a 103
    have rb' (k : ℕ) : (b (k+3+d) : ℤ) = 2 * b (k+2+d) + 4 * b (k+1+d) - 2 * b (k+d) := by
      simpa only [Nat.add_right_comm k d] using rb (k+d)
    have low := positive (fun k => (b (k+d) : ℤ) - m * (a k : ℤ)) 103
      (by intro k; rw [ra, rb']; ring) base.1 i hi
    have high := positive (fun k => ((m : ℤ)+1) * a k - b (k+d)) 103
      (by intro k; rw [ra, rb']; ring) base.2.1 i hi
    have h₁ : m * a i < b (i+d) := by exact_mod_cast sub_pos.mp low
    have h₂ : b (i+d) < (m+1) * a i := by exact_mod_cast sub_pos.mp high
    rintro ⟨t, ht⟩
    rw [ht, mul_comm (a i)] at h₁ h₂
    exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_right h₁)))
      (Nat.lt_of_mul_lt_mul_right h₂)
  · exact base.2.2 ⟨i, by omega⟩

lemma remove_factor (T : Finset ℕ) {u : ℕ} (hp : 0 < u) :
    (∏ t ∈ T, t) ≤ (∏ t ∈ T.erase u, t) * u := by
  by_cases h : u ∈ T
  · exact le_of_eq (prod_erase_mul T (fun t => t) h).symm
  rw [erase_eq_of_notMem h]
  exact Nat.le_mul_of_pos_right _ hp

/- Start with one factor of index i and all possible seeds. Every
additional factor of index n costs at most n+9 more on the index scale. -/
lemma prefix_bound (X Y : ℕ → ℕ) (S : List ℕ)
    (pp : 0 < ∏ t ∈ S.toFinset, t)
    (xp : ∀ i, 0 < X i) (xy : ∀ i, X i < Y i)
    (jump : ∀ i, (∏ t ∈ S.toFinset, t) * Y i < X (i+67))
    (grow : ∀ i j, X i * Y j < X (i+j+9)) (i n : ℕ)
    (T : Finset ℕ) (hT : ∀ t ∈ T, t ∈ S ∨ ∃ j < n, t=X j ∨ t=Y j) :
    (∏ t ∈ T, t) * Y i < X (i+67+n*(n+17)) := by
  induction n generalizing T with
  | zero =>
    have sub : T ⊆ S.toFinset := by
      intro t ht
      rcases hT t ht with h | ⟨j,hj,_⟩
      · exact List.mem_toFinset.mpr h
      · omega
    have le := Nat.le_of_dvd pp (prod_dvd_prod_of_subset T _ (fun v => v) sub)
    rw [zero_mul,add_zero]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ le) (jump i)
  | succ n ih =>
    let V := (T.erase (X n)).erase (Y n)
    have sub : ∀ t ∈ V, t ∈ S ∨ ∃ j < n, t=X j ∨ t=Y j := by
      intro t ht
      obtain ⟨hy,hx,ht⟩ := (show t ≠ Y n ∧ t ≠ X n ∧ t ∈ T by simpa [V] using ht)
      rcases hT t ht with h | ⟨j,hj,h⟩
      · exact Or.inl h
      exact Or.inr ⟨j, by
        by_contra! le
        have eq : j=n := by omega
        rw [eq] at h
        exact h.elim hx hy, h⟩
    have hle : (∏ t ∈ T, t) ≤ (∏ t ∈ V, t) * Y n * X n :=
      (remove_factor T (xp n)).trans (Nat.mul_le_mul_right _
        (remove_factor _ ((xp n).trans (xy n))))
    let a := i+67+n*(n+17)
    have hi : (∏ t ∈ V, t)*Y i < X a := ih V sub
    calc
      _ ≤ (∏ t ∈ V, t)*Y i*Y n*X n := by
        apply (Nat.mul_le_mul_right (Y i) hle).trans
        exact le_of_eq (by ring)
      _ ≤ X (a+n+9)*Y n := Nat.mul_le_mul
        ((Nat.mul_le_mul_right _ hi.le).trans (grow a n).le) (xy n).le
      _ < X (a+n+9+n+9) := grow _ _
      _ = _ := by dsimp only [a]; congr 1; ring

end PairDivisor

/-! ## Choosing two large factors -/

namespace PairDivisor

open Finset

lemma two_largest (S : List ℕ) (X Y : ℕ → ℕ)
    (xy : ∀ i, X i < Y i ∧ Y i < X (i+1)) (xp : ∀ i, 0 < X i)
    (pp : 0 < ∏ t ∈ S.toFinset, t)
    (jump : ∀ i, (∏ t ∈ S.toFinset, t) * Y i < X (i+67))
    (grow : ∀ i j, X i * Y j < X (i+j+9))
    (low : ∀ i j, Y (i+j+8) < X i * X j)
    (k z : ℕ) (hz : z = X k ∨ z = Y k) (ht : ¬ z ∣ ∏ t ∈ S.toFinset, t)
    (T : Finset ℕ) (hp : ∏ t ∈ T, t = z)
    (old : ∀ t ∈ T, t ∈ S ∨ ∃ i, i+67 ≤ k ∧ 4*i+1 < 3*k ∧ (t=X i ∨ t=Y i)) :
    ∃ i j u v : ℕ, j ≤ i ∧ i+67 ≤ k ∧ i+j+9 ≤ k ∧
      4*i+1 < 3*k ∧ k ≤ i+j^2+19*j+84 ∧ (u=X i ∨ u=Y i) ∧ (v=X j ∨ v=Y j) ∧
      u ≠ v ∧ u*v ∣ z := by
  have xm : Monotone X :=
    monotone_nat_of_le_succ fun i => ((xy i).1.trans (xy i).2).le
  have ym : Monotone Y :=
    monotone_nat_of_le_succ fun i => ((xy i).2.trans (xy (i+1)).1).le
  have bounds : X k ≤ z ∧ z ≤ Y k := by have := xy k; omega
  have zp := lt_of_lt_of_le (xp k) bounds.1
  have ordered (a b s t : ℕ) (ha : s=X a ∨ s=Y a) (hb : t=X b ∨ t=Y b)
      (h : s ≤ t) : a ≤ b := by
    by_contra! bad
    have := xm (show b+1 ≤ a by omega)
    have := xy b
    have := xy a
    omega
  have seeds {V : Finset ℕ} (he : ¬ (V \ S.toFinset).Nonempty) :
      (∏ t ∈ V, t) ∣ ∏ t ∈ S.toFinset, t := by
    apply prod_dvd_prod_of_subset
    intro t h
    by_contra ht
    exact he ⟨t,mem_sdiff.mpr ⟨h,ht⟩⟩
  have ne : (T \ S.toFinset).Nonempty := by
    by_contra hn
    apply ht
    rw [← hp]
    exact seeds hn
  let u := (T \ S.toFinset).max' ne
  obtain ⟨hu,hnu⟩ := mem_sdiff.mp (max'_mem _ ne)
  obtain ⟨i,hi,gi,ui⟩ := (old u hu).resolve_left (fun h => hnu (List.mem_toFinset.mpr h))
  have uy : u ≤ Y i := by have := xy i; omega
  have pe : (∏ t ∈ T.erase u, t) * u = z :=
    (prod_erase_mul T (fun t => t) hu).trans hp
  have ne' : ((T.erase u) \ S.toFinset).Nonempty := by
    by_contra hn
    have hh := Nat.le_of_dvd pp (seeds hn)
    apply bounds.1.not_gt
    calc
      z = _ := pe.symm
      _ ≤ (∏ t ∈ S.toFinset, t) * Y i := Nat.mul_le_mul hh uy
      _ < X k := (jump i).trans_le (xm hi)
  let v := (T.erase u \ S.toFinset).max' ne'
  obtain ⟨hv,hnv⟩ := mem_sdiff.mp (max'_mem _ ne')
  obtain ⟨j,_,_,vj⟩ := (old v (mem_of_mem_erase hv)).resolve_left
    (fun h => hnv (List.mem_toFinset.mpr h))
  have ji := ordered j i v u vj ui
    (le_max' _ v (mem_sdiff.mpr ⟨mem_of_mem_erase hv,hnv⟩))
  have dv : u*v ∣ z := by
    rw [← pe, mul_comm _ u]
    exact mul_dvd_mul_left _ (dvd_prod_of_mem (fun t => t) hv)
  have l : Y (i+j+8) < z := by
    have := xy i
    have := xy j
    exact (low i j).trans_le ((Nat.mul_le_mul (by omega) (by omega)).trans
      (Nat.le_of_dvd zp dv))
  have le : i+j+9 ≤ k := by
    by_contra! bad
    exact l.not_ge (bounds.2.trans (ym (by omega)))
  have pref (t : ℕ) (h : t ∈ T.erase u) : t ∈ S ∨ ∃ a < j+1, t = X a ∨ t = Y a := by
    by_cases hts : t ∈ S
    · exact Or.inl hts
    obtain ⟨a,_,_,ha⟩ := (old t (mem_of_mem_erase h)).resolve_left hts
    have tl : t ≤ v := le_max' _ t (mem_sdiff.mpr ⟨h,fun e => hts (List.mem_toFinset.mp e)⟩)
    exact Or.inr ⟨a, Nat.lt_succ_of_le (ordered a j t v ha vj tl),ha⟩
  have less : X k < X (i+67+(j+1)*(j+1+17)) := by
    apply lt_of_le_of_lt bounds.1
    rw [← pe]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ uy)
      (prefix_bound X Y S pp xp (fun n => (xy n).1) jump grow i (j+1) _ pref)
  have half : k < i+67+(j+1)*(j+1+17) := lt_of_not_ge (less.not_ge ∘ fun h => xm h)
  have ub : k ≤ i+j^2+19*j+84 := by nlinarith only [half]
  exact ⟨i,j,u,v,ji,hi,le,gi,ub,ui,vj,(ne_of_mem_erase hv).symm,dv⟩

end PairDivisor

/-! ## Reduction to two divisibility statements -/

namespace OMA.R_oeis_a126326_R1_H1_R2

/-- Exclude simultaneous divisors from two distinct earlier terms
in the indicated range for the first sequence. -/
def H1 : Prop :=
  ∀ X Y : ℕ → ℕ,
    (∀ n, (X (n+3) : ℤ) = 2*X (n+2)+4*X (n+1)-2*X n) →
    (∀ n, (Y (n+3) : ℤ) = 2*Y (n+2)+4*Y (n+1)-2*Y n) →
    X 0 = 15620 → X 1 = 48364 → X 2 = 149028 →
    Y 0 = 19556 → Y 1 = 61552 → Y 2 = 188140 →
    ∀ i j k : ℕ, j ≤ i → i+67 ≤ k → i+j+9 ≤ k →
      4*i+1 < 3*k → k ≤ i+j^2+19*j+84 →
      ∀ u v : ℕ, (u=X i ∨ u=Y i) → (v=X j ∨ v=Y j) → u ≠ v → ¬ u*v ∣ X k

/-- Exclude simultaneous divisors from two distinct earlier terms
in the indicated range for the second sequence. -/
def H2 : Prop :=
  ∀ X Y : ℕ → ℕ,
    (∀ n, (X (n+3) : ℤ) = 2*X (n+2)+4*X (n+1)-2*X n) →
    (∀ n, (Y (n+3) : ℤ) = 2*Y (n+2)+4*Y (n+1)-2*Y n) →
    X 0 = 15620 → X 1 = 48364 → X 2 = 149028 →
    Y 0 = 19556 → Y 1 = 61552 → Y 2 = 188140 →
    ∀ i j k : ℕ, j ≤ i → i+67 ≤ k → i+j+9 ≤ k →
      4*i+1 < 3*k → k ≤ i+j^2+19*j+84 →
      ∀ u v : ℕ, (u=X i ∨ u=Y i) → (v=X j ∨ v=Y j) → u ≠ v → ¬ u*v ∣ Y k

open Finset PairDivisor

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_oeis_a126326_R1.H1 := by
  intro first second
  let S : List ℕ := [1, 2, 5, 9, 13, 31, 35, 92, 118, 280, 516, 752, 1618, 1968, 5090, 6594]
  let step : (List ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ) :=
    fun (l,e,h,d) => let x := 2*e+h-d; (l ++ [x,x+h], x+h, 2*e, h)
  let q := fun i : ℕ => step^[i] (S, 6594, 3936, 1504)
  let X := fun i => 2 * (q i).2.1 + (q i).2.2.1 - (q i).2.2.2
  let Y := fun i => X i + (q i).2.2.1
  have pair_advance (k : ℕ) :
      q (k + 1) = ((q k).1 ++ [X k, Y k], Y k, 2 * (q k).2.1, (q k).2.2.1) := by
    exact Function.iterate_succ_apply' _ _ _

  have pair_invariant (k : ℕ) :
      (q k).2.2.1 < (q k).2.1 ∧ 2 * (q k).2.2.2 < (q k).2.2.1 ∧ 0 < (q k).2.2.2 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pair_advance]
      dsimp only [Y, X] at ih ⊢
      omega

  have pair_order (k : ℕ) : X k < Y k ∧ Y k < X (k + 1) := by
    have inv := pair_invariant k
    change X k < X k + (q k).2.2.1 ∧
      Y k < 2 * (q (k + 1)).2.1 + (q (k + 1)).2.2.1 - (q (k + 1)).2.2.2
    rw [pair_advance]
    dsimp only at inv ⊢
    omega

  have xmono : Monotone X :=
    monotone_nat_of_le_succ fun i => ((pair_order i).1.trans (pair_order i).2).le

  have pair_laws (k : ℕ) :
      (X k : ℤ) = 2 * (q k).2.1 + (q k).2.2.1 - (q k).2.2.2 ∧
      (Y k : ℤ) = X k + (q k).2.2.1 ∧
      ((q (k + 1)).2.1 : ℤ) = Y k ∧
      ((q (k + 1)).2.2.1 : ℤ) = 2 * (q k).2.1 ∧
      ((q (k + 1)).2.2.2 : ℤ) = (q k).2.2.1 := by
    have inv := pair_invariant k
    have hd : (q k).2.2.2 ≤ 2 * (q k).2.1 + (q k).2.2.1 := by omega
    simp only [pair_advance, X, Y, Nat.cast_add, Nat.cast_sub hd,
      Nat.cast_mul, Nat.cast_ofNat, and_self]

  have pair_recurrences (k : ℕ) :
      (X (k + 3) : ℤ) = 2 * X (k + 2) + 4 * X (k + 1) - 2 * X k ∧
      (Y (k + 3) : ℤ) = 2 * Y (k + 2) + 4 * Y (k + 1) - 2 * Y k := by
    obtain ⟨a, b, c, d, e⟩ := pair_laws k
    obtain ⟨f, g, h, i, j⟩ := pair_laws (k + 1)
    obtain ⟨l, m, o, p, r⟩ := pair_laws (k + 2)
    obtain ⟨s, t, _, _, _⟩ := pair_laws (k + 3)
    constructor <;> linarith only [a, b, c, d, e, f, g, h, i, j, l, m, o, p, r, s, t]

  have term_origin (k u : ℕ) (hu : u ∈ (q k).1) :
      u ∈ S ∨ ∃ i < k, u = X i ∨ u = Y i := by
    induction k with
    | zero => exact Or.inl hu
    | succ k ih =>
      rw [pair_advance] at hu
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with hold | hnew
      · rcases ih hold with hseed | ⟨i, hi, hterm⟩
        · exact Or.inl hseed
        · exact Or.inr ⟨i, hi.trans (Nat.lt_succ_self k), hterm⟩
      · exact Or.inr ⟨k, Nat.lt_succ_self k, hnew⟩

  have rx (n : ℕ) := (pair_recurrences n).1
  have ry (n : ℕ) := (pair_recurrences n).2
  have seed_free (k : ℕ) : (¬ X k ∣ ∏ u ∈ S.toFinset, u) ∧ (¬ Y k ∣ ∏ u ∈ S.toFinset, u) := by
    let P := ∏ u ∈ S.toFinset, u
    by_cases h : k < 58
    · have hsmall : ∀ i : Fin 58, (¬ X i.val ∣ P) ∧ (¬ Y i.val ∣ P) := by decide +kernel
      exact hsmall ⟨k, h⟩
    · have hpos : 0 < P := by decide +kernel
      have hlt : P < X k := (show P < X 58 by decide +kernel).trans_le (xmono (by omega))
      exact ⟨fun hd => hlt.not_ge (Nat.le_of_dvd hpos hd),
        fun hd => (hlt.trans (pair_order k).1).not_ge (Nat.le_of_dvd hpos hd)⟩
  let Z := fun t : Bool => if t then Y else X
  have rz (t : Bool) (k : ℕ) : (Z t (k+3) : ℤ) =
      2 * Z t (k+2) + 4 * Z t (k+1) - 2 * Z t k := by
    cases t
    · exact rx k
    · exact ry k
  have nearby (u v : Bool) (i k : ℕ) (h : i < k) (h' : k ≤ i+66) : ¬ Z u i ∣ Z v k := by
    have table : ∀ a b : Bool, ∀ e : Fin 66,
        let d := e.val + 1
        let m := Z b (103+d) / Z a 103
        let good := fun g : ℕ → ℤ => 0 < g 103 ∧ g 103 ≤ g 104 ∧ g 104 ≤ g 105
        good (fun j => (Z b (j+d) : ℤ) - m * (Z a j : ℤ)) ∧
        good (fun j => ((m : ℤ)+1) * Z a j - Z b (j+d)) ∧
        ∀ j : Fin 103, ¬ Z a j.val ∣ Z b (j.val+d) := by decide +kernel
    let d : Fin 66 := ⟨k-i-1, by omega⟩
    have eq : k = i+(d.val+1) := by dsimp [d]; omega
    rw [eq]
    exact no_dvd _ _ _ (rz u) (rz v) (table u v d) i
  -- Even the product of every seed cannot cross a gap of 67 pairs.
  let P := ∏ t ∈ S.toFinset, t
  have large_jump (i : ℕ) : P * Y i < X (i+67) := by
    have ht := positive (fun k => (X (k+67) : ℤ) - (P : ℤ) * Y k) 0 (by
      intro k
      simp only [Nat.add_right_comm k 3 67, Nat.add_right_comm k 2 67, Nat.add_right_comm k 1 67]
      rw [rx, ry]; ring) (by decide +kernel) i (Nat.zero_le _)
    exact_mod_cast sub_pos.mp ht
  -- Bounds for a product of two terms which can be iterated.
  let L := fun i j => (X i : ℤ) * X j - Y (i+j+8)
  let H := fun i j => (X (i+j+9) : ℤ) - X i * (Y j : ℤ)
  have ls (i j : ℕ) : L i j = L j i := by
    dsimp [L]; rw [mul_comm, Nat.add_comm i j]
  have lr (i j : ℕ) : L i (j+3) = 2 * L i (j+2) + 4 * L i (j+1) - 2 * L i j := by
    dsimp [L]
    rw [show i+(j+3)+8 = i+j+8+3 by omega, show i+(j+2)+8 = i+j+8+2 by omega,
      show i+(j+1)+8 = i+j+8+1 by omega, rx j, ry (i+j+8)]
    ring
  have hr (i j : ℕ) : H i (j+3) = 2 * H i (j+2) + 4 * H i (j+1) - 2 * H i j := by
    dsimp [H]
    rw [show i+(j+3)+9 = i+j+9+3 by omega, show i+(j+2)+9 = i+j+9+2 by omega,
      show i+(j+1)+9 = i+j+9+1 by omega, ry j, rx (i+j+9)]
    ring
  have hc (i j : ℕ) : H (i+3) j = 2*H (i+2) j + 4*H (i+1) j - 2*H i j := by
    dsimp [H]
    rw [show i+3+j+9 = i+j+9+3 by omega, show i+2+j+9 = i+j+9+2 by omega,
      show i+1+j+9 = i+j+9+1 by omega, rx i, rx (i+j+9)]
    ring
  have low (i j : ℕ) : Y (i+j+8) < X i * X j := by
    have h := quadrant L 0 lr (by
      intro a b; rw [ls _ b, ls (a+2) b, ls (a+1) b, ls a b]; exact lr _ _)
      (by decide +kernel) i j (Nat.zero_le _) (Nat.zero_le _)
    change 0 < (X i : ℤ) * X j - Y (i+j+8) at h
    exact_mod_cast sub_pos.mp h
  have grow (i j : ℕ) : X i * Y j < X (i+j+9) := by
    have h := quadrant H 0 hr hc (by decide +kernel) i j (Nat.zero_le _) (Nat.zero_le _)
    change 0 < (X (i+j+9) : ℤ) - X i * (Y j : ℤ) at h
    exact_mod_cast sub_pos.mp h

  have xp (i : ℕ) : 0 < X i := lt_of_lt_of_le (by decide +kernel : 0 < X 0) (xmono (Nat.zero_le _))

  have gap (u v : Bool) (i k : ℕ) (h : i < k) (U : Finset ℕ) (hU : U ⊆ (q k).1.toFinset)
      (hu : Z u i ∈ U) (hp : ∏ t ∈ U, t = Z v k) :
      i+67 ≤ k ∧ 4*i+1 < 3*k := by
    have he : i+67 ≤ k := by
      by_contra! bad
      exact nearby u v i k h (by omega) (hp ▸ dvd_prod_of_mem (fun t => t) hu)
    refine ⟨he,product_gap X Y rx ry (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) S.toFinset (by decide +kernel)
      u v i k he (U.erase (Z u i)) ?_ ?_⟩
    · intro t ht hn
      obtain ⟨j,_,hj⟩ := (term_origin k t (List.mem_toFinset.mp (hU (mem_of_mem_erase ht)))).resolve_left
        (fun e => hn (List.mem_toFinset.mpr e))
      exact ⟨j,hj⟩
    · have hv : Z v k = Z u i * (∏ t ∈ U.erase (Z u i), t) := by
        rw [mul_comm]
        exact ((prod_erase_mul _ (fun t => t) hu).trans hp).symm
      cases u <;> cases v <;> exact hv
  have exclude_product (k z : ℕ) (hz : z = X k ∨ z = Y k) (U : Finset ℕ)
      (hU : U ⊆ (q k).1.toFinset) (hp : ∏ u ∈ U, u = z) : False := by
    have older (u : ℕ) (hu : u ∈ U) :
        u ∈ S ∨ ∃ i, i+67 ≤ k ∧ 4*i+1 < 3*k ∧ (u=X i ∨ u=Y i) := by
      rcases term_origin k u (List.mem_toFinset.mp (hU hu)) with h | ⟨i, hi, h⟩
      · exact Or.inl h
      have less : i+67 ≤ k ∧ 4*i+1 < 3*k := by
        rcases h with rfl | rfl <;> rcases hz with rfl | rfl
        · exact gap false false i k hi U hU hu hp
        · exact gap false true i k hi U hU hu hp
        · exact gap true false i k hi U hU hu hp
        · exact gap true true i k hi U hU hu hp
      exact Or.inr ⟨i,less.1,less.2,h⟩
    have nt : ¬ z ∣ ∏ t ∈ S.toFinset, t := by
      rcases hz with rfl | rfl
      · exact (seed_free k).1
      · exact (seed_free k).2
    obtain ⟨i,j,u,v,ji,hi,le,gi,ub,ti,tj,ne,dv⟩ :=
      two_largest S X Y pair_order xp (by decide +kernel) large_jump grow low k z hz nt U hp older
    rcases hz with rfl | rfl
    · exact first X Y rx ry (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) i j k ji hi le gi ub u v ti tj ne dv
    · exact second X Y rx ry (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) i j k ji hi le gi ub u v ti tj ne dv

  intro k
  constructor
  · rintro ⟨U, hU, _, hp⟩
    exact exclude_product k (X k) (Or.inl rfl) U hU hp
  · rintro ⟨U, hU, _, hp⟩
    change ∏ u ∈ U, u = Y k at hp
    have no : X k ∉ U := by
      intro h
      have hd : X k ∣ Y k := hp ▸ dvd_prod_of_mem (fun u => u) h
      obtain ⟨t, ht⟩ := hd
      have big := (pair_order k).1
      have ht' : 1 < t := Nat.lt_of_mul_lt_mul_left (show X k * 1 < X k * t by rw [mul_one, ← ht]; exact big)
      have bound : X k * 2 ≤ Y k := (Nat.mul_le_mul_left _ ht').trans_eq ht.symm
      have inv := pair_invariant k
      dsimp only [Y, X] at bound
      omega
    apply exclude_product k (Y k) (Or.inr rfl) U _ hp
    intro u hu
    have h := List.mem_toFinset.mp (hU hu)
    change u ∈ (q k).1 ++ [X k] at h
    simp only [List.mem_append, List.mem_singleton] at h
    exact List.mem_toFinset.mpr (h.resolve_right (fun he => no (he ▸ hu)))

end OMA.R_oeis_a126326_R1_H1_R2
