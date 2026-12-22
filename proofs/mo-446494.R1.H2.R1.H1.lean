import OMAReductions.R_mo_446494_R1_H2_R1
import Mathlib

/-!
# A denominator bound for the sum of four integer-valued polynomials

Step mo-446494.R1.H2.R1.H1 of the reduction in #283317 by @TheBeems.
Credit: @NIGHTPURI.

The statement asks for 33 and 14. We prove 36 and 15 in `four_cubes_trace`.
We use the undivided Hadamard coordinates, so the right hand side of the
cubic form is sixteen times the original sum of cubes.

Background: the special fibres in MathOverflow 446494, the discussion of
Markoff descent in #279766, and the first-slope and interpolation arguments
of @TheBeems in #283317. Parts of the integer-weight calculations also
appear in my reduction of H3 in #334379.

* `trace_flat`: if the trace has integral coefficients at 3 on a disc
  with target 4 modulo 9, the linear coefficient vanishes modulo 3.
* `signed_regular` uses Vieta descent with polynomial numerators to
  preclude poles at the central residue. `central_jet` then fixes the
  first variation of the trace.
* `local_lower_bound` uses just the two fractional radii 7/12 and 1/2.
  The first gives an order obstruction. The second would require a
  polynomial H with H^3 + H equal to a nonconstant linear polynomial.
* `initial_factorial` is a Newton interpolation bound proved by removing
  one factor X - j at a time. `twelve_local` adds orders 5, 4 and 3 at
  three distinct residues. `trace_depth` and `large_degree` finish.

This proves the trace step. The conjecture about the slope itself is open.
-/

namespace FourCubesTrace
open Polynomial

abbrev K := ZMod 3
def residue (x : ℚ) (r : K) : Prop :=
  ∃ a b : ℤ, (b : K) ≠ 0 ∧ x * (b : ℚ) = (a : ℚ) ∧ r * (b : K) = (a : K)
theorem res_ofInt (a : ℤ) : residue a a :=
  ⟨a,1,by simp,by simp,by simp⟩

theorem res_zero : residue 0 0 := by simpa using res_ofInt 0

theorem res_atZero {r : K} (h : residue 0 r) : r = 0 := by
  obtain ⟨a,b,hb,ha,hr⟩ := h
  have : a = 0 := by exact_mod_cast (show (a:ℚ) = 0 by rw [← ha, zero_mul])
  rw [this,Int.cast_zero] at hr
  exact (mul_eq_zero.mp hr).resolve_right hb

theorem res_add {x y : ℚ} {r s : K} (h : residue x r) (j : residue y s) : residue (x+y) (r+s) := by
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

theorem res_mul {x y : ℚ} {r s : K} (h : residue x r) (j : residue y s) : residue (x*y) (r*s) := by
  obtain ⟨a,b,hb,ha,hr⟩ := h
  obtain ⟨c,d,hd,hc,hs⟩ := j
  refine ⟨a*c,b*d,?_,?_,?_⟩
  · rw [Int.cast_mul]
    exact mul_ne_zero hb hd
  · rw [Int.cast_mul,Int.cast_mul,← ha,← hc]
    ring
  · rw [Int.cast_mul,Int.cast_mul,← hr,← hs]
    ring

theorem res_neg {x : ℚ} {r : K} (h : residue x r) : residue (-x) (-r) := by
  simpa using res_mul (res_ofInt (-1)) h

theorem res_power {k : ℤ} (hk : 0 < k) : residue ((3:ℚ)^k) 0 := by
  lift k to ℕ using hk.le with n
  have hn : n ≠ 0 := by omega
  have z : (3:K) = 0 := by decide
  simpa [z,zero_pow hn] using res_ofInt ((3:ℤ)^n)

theorem integerUnit (z : ℤ) (hn : z ≠ 0) :
    ∃ a : ℤ, (a:K) ≠ 0 ∧ z = (3:ℤ)^(padicValNat 3 z.natAbs)*a := by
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

theorem rationalUnit {x : ℚ} (hx : x ≠ 0) :
    ∃ u : ℚ, ∃ v : K, v ≠ 0 ∧ residue u v ∧ x = 3^(padicValRat 3 x)*u := by
  obtain ⟨a,ha,ea⟩ := integerUnit x.num (by simpa)
  obtain ⟨b,hb,eb⟩ := integerUnit x.den (by exact_mod_cast x.den_ne_zero)
  rw [Int.natAbs_natCast] at eb
  have nb : (b:ℚ) ≠ 0 := by
    have h : b ≠ 0 := by intro e; rw [e,Int.cast_zero] at hb; contradiction
    exact_mod_cast h
  refine ⟨(a:ℚ)/b,(a:K)/b,div_ne_zero ha hb,⟨a,b,hb,div_mul_cancel₀ _ nb,div_mul_cancel₀ _ hb⟩,?_⟩
  have en := congrArg (Int.cast (R:=ℚ)) ea
  have ed := congrArg (Int.cast (R:=ℚ)) eb
  push_cast at en ed
  rw [padicValRat_def,padicValInt,zpow_sub₀ (by norm_num : (3:ℚ) ≠ 0),
    zpow_natCast,zpow_natCast]
  calc
    x = (x.num:ℚ)/x.den := x.num_div_den.symm
    _ = _ := by rw [en,ed]; ring

def gr (k d : ℤ) (f : ℚ[X]) (F : K[X]) : Prop :=
  ∀ i : ℕ, residue ((3:ℚ) ^ (d - k*i) * f.coeff i) (F.coeff i)

lemma gr_atZero {k d : ℤ} {F : K[X]} (h : gr k d 0 F) : F = 0 := by
  ext i
  have hi := h i
  rw [coeff_zero,mul_zero] at hi
  rw [coeff_zero,res_atZero hi]

lemma gr_add {k d : ℤ} {f g : ℚ[X]} {F G : K[X]}
    (hf : gr k d f F) (hg : gr k d g G) : gr k d (f+g) (F+G) := by
  intro i
  rw [coeff_add,coeff_add,mul_add]
  exact res_add (hf i) (hg i)

lemma gr_neg {k d : ℤ} {f : ℚ[X]} {F : K[X]}
    (hf : gr k d f F) : gr k d (-f) (-F) := by
  intro i
  rw [coeff_neg,coeff_neg,mul_neg]
  exact res_neg (hf i)

lemma gr_unique {k d : ℤ} {f : ℚ[X]} {F G : K[X]}
    (hf : gr k d f F) (hg : gr k d f G) : F = G := by
  have t := gr_add hf (gr_neg hg)
  rw [add_neg_cancel] at t
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using gr_atZero t)

lemma gr_lower {k d e : ℤ} {f : ℚ[X]} {F : K[X]} (hf : gr k d f F)
    (h : d < e) : gr k e f 0 := by
  intro i
  rw [coeff_zero, show e-k*i = (e-d)+(d-k*i) by omega,
      zpow_add₀ (by norm_num : (3:ℚ) ≠ 0),mul_assoc]
  simpa only [zero_mul] using res_mul (res_power (sub_pos.mpr h)) (hf i)

lemma res_sum {α : Type} (A : Finset α) (u : α → ℚ) (v : α → K)
    (H : ∀ i ∈ A, residue (u i) (v i)) :
    residue (∑ i ∈ A, u i) (∑ i ∈ A, v i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using res_zero
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact res_add (H i (by simp)) (ih (fun j hj => H j (by simp [hj])))

lemma gr_mul {k d e : ℤ} {f g : ℚ[X]} {F G : K[X]}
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

lemma gr_int (k a : ℤ) : gr k 0 (C (a:ℚ)) (C (a:K)) := by
  intro i
  rw [coeff_C,coeff_C]
  split
  · subst i
    simpa using res_ofInt a
  · rw [mul_zero]
    exact res_zero

lemma gr_three (k : ℤ) : gr k (-1) 3 1 := by
  intro i
  rw [← C_ofNat (R := ℚ) (n := 3),coeff_C,coeff_one]
  split
  · subst i
    simpa using res_ofInt 1
  · rw [mul_zero]
    exact res_zero

lemma gr_var (k : ℤ) : gr k k X X := by
  intro i
  rw [coeff_X,coeff_X]
  split
  · subst i
    simpa using res_ofInt 1
  · rw [mul_zero]
    exact res_zero

lemma gr_top (k : ℤ) (h : ℚ[X] → ℤ)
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

lemma gr_sq {k d : ℤ} {f : ℚ[X]} {F : K[X]}
    (hf : gr k d f F) : gr k (2*d) (f^2) (F^2) := by
  simpa only [pow_two,two_mul] using gr_mul hf hf

lemma gr_cube {k d : ℤ} {f : ℚ[X]} {F : K[X]}
    (hf : gr k d f F) : gr k (3*d) (f^3) (F^3) := by
  rw [show 3*d=2*d+d by omega,pow_succ,pow_succ]
  exact gr_mul (gr_sq hf) hf

lemma gr_pair {U V : K[X]} (hu : U ≠ 0) : U^2 + V^2 ≠ 0 := by
  intro eq
  have e := congrArg leadingCoeff (eq_neg_of_add_eq_zero_left eq)
  rw [leadingCoeff_pow,leadingCoeff_neg,leadingCoeff_pow] at e
  have h : ∀ u v : K, u^2 = -(v^2) → u = 0 := by decide
  exact hu (leadingCoeff_eq_zero.mp (h _ _ e))

lemma gr_mute {k d : ℤ} (P Q : ℤ) (h0 : 0 < d) (hk : k < d) :
    gr k d (16 * (C (P:ℚ) * X + C (Q:ℚ))) 0 := by
  have t := gr_lower (gr_mul (gr_int k P) (gr_var k)) (show 0+k < d by omega)
  have c := gr_lower (gr_int k Q) h0
  have m := gr_mul (gr_int k 16) (gr_add t c)
  simpa only [zero_add,Int.cast_ofNat,C_ofNat,mul_zero] using m

lemma gr_six {k : ℤ} : gr k (-1) 6 2 := by
  have t := gr_mul (gr_three k) (gr_int k 2)
  simp only [Int.cast_ofNat, C_ofNat, one_mul,add_zero] at t
  norm_num at t
  exact t

lemma gr_square_sum {k a b c : ℤ} {u v w : ℚ[X]} {U V W : K[X]}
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

lemma res_eval {f : ℚ[X]} {F : K[X]} (g : gr 0 0 f F) (x : ℤ) :
    residue (f.eval (x:ℚ)) (F.eval (x:K)) := by
  have rpow (i : ℕ) : residue ((x:ℚ)^i) ((x:K)^i) := by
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

lemma res_unique {x : ℚ} {r s : K} (h : residue x r) (g : residue x s) : r = s := by
  have h' := res_add h (res_neg g)
  rw [add_neg_cancel] at h'
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using res_atZero h')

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

noncomputable def form (s u v w : ℚ[X]) := s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w

lemma form_swap (s u v w : ℚ[X]) : form s u v w = form s v u w := by
  unfold form
  ring

lemma form_flip (s u v w : ℚ[X]) : form s u v w = form s u w v := by
  unfold form
  ring

lemma form_scaled (t s u v w : ℚ[X]) :
    form (t*s) (t*u) (t*v) (t*w) = t^3 * form s u v w := by
  unfold form
  ring

lemma form_mutate (s u v w : ℚ[X]) :
    form (s*s) (-(s*u+2*v*w)) (s*v) (s*w) = s^3 * form s u v w := by
  unfold form
  ring

set_option maxHeartbeats 700000 in
lemma boundary_balance (k : ℤ) (h : ℚ[X] → ℤ)
    (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → k*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ k*i - padicValRat 3 (f.coeff i) = h f))
    (s u v w : ℚ[X]) {L : ℚ[X]} {R S : K[X]}
    (gs : gr k 0 s S) (ns : S ≠ 0) (gl : gr k 0 L R)
    (diff : S^3 ≠ R) (hu : h v ≤ h u) (hv : h w ≤ h v)
    (eq : s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w = L) :
    0 < h v ∧ 0 ≤ h w ∧ h u = h v + h w := by
  obtain ⟨U,gu,nu⟩ := gr_top k h hh u
  obtain ⟨V,gv,nv⟩ := gr_top k h hh v
  obtain ⟨W,gw,nw⟩ := gr_top k h hh w
  obtain ⟨Z,gz,nz⟩ := gr_square_sum gu gv gw hu hv
  have gt := gr_cube gs
  have gq := gr_mul (gr_mul (gr_three k) gs) gz
  have gp := gr_mul (gr_mul (gr_mul gr_six gu) gv) gw
  have big : 0 < h u := by
    by_contra! e
    have r := gr_add (gr_add gt (gr_lower gq (by omega))) (gr_lower gp (by omega))
    rw [eq,add_zero,add_zero] at r
    exact diff (gr_unique r gl)
  have dom : 3*0 < -1+0+2*h u := by omega
  have g := gr_add (gr_lower gt dom) gq
  rw [one_mul,zero_add] at g
  rcases lt_trichotomy (-1+0+2*h u) (-1+h u+h v+h w) with lo | same | hi
  · have t := gr_add (gr_lower g lo) gp
    rw [eq,zero_add] at t
    have bad := gr_unique t (gr_lower gl (by omega))
    have two : (2:K[X]) ≠ 0 := by
      rw [← C_ofNat (R:=K) (n:=2)]
      exact C_ne_zero.mpr (by decide)
    exact False.elim (mul_ne_zero (mul_ne_zero (mul_ne_zero two (nu (by omega)))
      (nv (by omega))) (nw (by omega)) bad)
  · omega
  · have t := gr_add g (gr_lower gp hi)
    rw [eq,add_zero (S*Z)] at t
    have bad := gr_unique t (gr_lower gl (by omega))
    exact False.elim (mul_ne_zero ns (nz (nu (by omega)) (by omega)) bad)

lemma boundary_cap (h : ℚ[X] → ℤ)
    (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → (0:ℤ)*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ (0:ℤ)*i - padicValRat 3 (f.coeff i) = h f))
    {f : ℚ[X]} {b : ℤ} (bp : 0 < b) (f0 : gr 0 b f 0) : h f < b := by
  obtain ⟨F,g,n⟩ := gr_top 0 h hh f
  by_contra! le
  apply n (bp.trans_le le)
  rcases le.eq_or_lt with rfl | lt
  · exact gr_unique g f0
  · exact gr_unique g (gr_lower f0 lt)

set_option maxHeartbeats 600000 in
lemma boundary_drop (h : ℚ[X] → ℤ)
    (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → (0:ℤ)*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ (0:ℤ)*i - padicValRat 3 (f.coeff i) = h f))
    {s u v w L : ℚ[X]} {S R : K[X]} (gs : gr 0 0 s S) (gl : gr 0 0 L R)
    (hu : h v < h u) (hv : h w ≤ h v) (hp : 0 < h v) (hc : h u = h v + h w)
    (eq : form s u v w = L) :
    h (-(s*u+2*v*w)) < h u ∧ h (s*v) < h u ∧ h (s*w) < h u := by
  obtain ⟨U,gu,nu⟩ := gr_top 0 h hh u
  obtain ⟨V,gv,_⟩ := gr_top 0 h hh v
  obtain ⟨W,gw,_⟩ := gr_top 0 h hh w
  have nz := nu (hp.trans hu)
  have g := gr_add (gr_add (gr_sq gu) (gr_lower (gr_sq gv) (by omega)))
    (gr_lower (gr_sq gw) (by omega))
  rw [add_zero,add_zero] at g
  have q := gr_mul (gr_mul (gr_three 0) gs) g
  have t := gr_add (gr_lower (gr_cube gs) (by omega)) q
  have p := gr_mul (gr_mul (gr_mul gr_six gu) gv) gw
  rw [show -1+h u+h v+h w = -1+0+2*h u by omega] at p
  have f := gr_add t p
  unfold form at eq
  simp only [eq,zero_add,one_mul] at f
  have bad := gr_unique f (gr_lower gl (by omega))
  have z : S*U+2*V*W=0 := by
    apply mul_right_cancel₀ nz
    linear_combination bad
  have t2 : gr 0 0 2 2 := by simpa only [Int.cast_ofNat, C_ofNat] using gr_int 0 2
  have a := gr_mul (gr_mul t2 gv) gw
  rw [zero_add,← hc] at a
  have b := gr_mul gs gu
  rw [zero_add] at b
  have m := gr_neg (gr_add b a)
  rw [z,neg_zero] at m
  exact ⟨boundary_cap h hh (by omega) m,
    boundary_cap h hh (by omega) (gr_lower (gr_mul gs gv) (by omega)),
    boundary_cap h hh (by omega) (gr_lower (gr_mul gs gw) (by omega))⟩

set_option maxHeartbeats 600000 in
lemma boundary_end (h : ℚ[X] → ℤ)
    (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → (0:ℤ)*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ (0:ℤ)*i - padicValRat 3 (f.coeff i) = h f))
    {s u v w L : ℚ[X]} {S R : K[X]} (gs : gr 0 0 s S) (gl : gr 0 0 L R)
    (hu : h u = h v) (hv : 0 < h v) (hw : h w = 0)
    (eq : form s u v w = L) :
    ∃ U V W : K[X], U ≠ 0 ∧ gr 0 0 w W ∧ S*(U^2+V^2)+2*U*V*W = 0 := by
  obtain ⟨U,gu,nu⟩ := gr_top 0 h hh u
  obtain ⟨V,gv,_⟩ := gr_top 0 h hh v
  obtain ⟨W,gw,_⟩ := gr_top 0 h hh w

  rw [hw] at gw
  rw [hu] at gu nu
  have b := gr_add (gr_add (gr_sq gu) (gr_sq gv)) (gr_lower (gr_sq gw) (by omega))
  rw [add_zero] at b
  have a := gr_mul (gr_mul (gr_three 0) gs) b
  have g := gr_add (gr_lower (gr_cube gs) (by omega)) a
  have t := gr_mul (gr_mul (gr_mul gr_six gu) gv) gw
  rw [show -1+h v+h v+0 = -1+0+2*h v by omega] at t
  have f := gr_add g t
  unfold form at eq
  simp only [eq,zero_add,one_mul] at f
  exact ⟨U,V,W,nu hv,gw,gr_unique f (gr_lower gl (by omega))⟩

lemma nonsingular_pair {S W U V : K[X]} (hs : S.coeff 0 = 1)
    (hu : U ≠ 0) (hz : S*(U^2+V^2)+2*U*V*W = 0) :
    ∃ P Q : K[X], P.coeff 0 ≠ 0 ∧ Q.coeff 0 ≠ 0 ∧
      S*(P^2+Q^2)+2*P*Q*W = 0 := by
  have g := congrArg (fun f : K[X] => f.coeff 0) hz
  simp only [coeff_add, pow_two, mul_coeff_zero, hs, coeff_zero, one_mul] at g
  by_cases h : U.coeff 0 = 0
  · have v0 : V.coeff 0 = 0 := by
      simp only [h,zero_mul,mul_zero,zero_add,add_zero] at g
      exact eq_zero_of_mul_self_eq_zero g
    obtain ⟨P,hP⟩ := X_dvd_iff.mpr h
    obtain ⟨Q,hQ⟩ := X_dvd_iff.mpr v0
    have np : P ≠ 0 := by rintro rfl; simp [hP] at hu
    have e : S*(P^2+Q^2)+2*P*Q*W = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero : (X:K[X]) ≠ 0))
      rw [hP,hQ] at hz
      linear_combination hz
    exact nonsingular_pair hs np e
  · have v0 : V.coeff 0 ≠ 0 := by
      intro he
      simp only [he,mul_zero,zero_mul,add_zero] at g
      exact mul_ne_zero h h g
    exact ⟨U,V,h,v0,hz⟩
termination_by U.natDegree
decreasing_by rw [hP,natDegree_X_mul np]; omega

lemma boundary_tangent {S W U V : K[X]} (hs : S.coeff 0 = 1)
    (hu : U ≠ 0) (hz : S*(U^2+V^2)+2*U*V*W = 0) :
    (W^2-S^2).coeff 0 = 0 ∧ (W^2-S^2).coeff 1 = 0 := by
  obtain ⟨P,Q,np,nq,h⟩ := nonsingular_pair hs hu hz
  have q : ∀ x : K, x ≠ 0 → x*x = 1 := by decide
  have e : (2*P*Q)^2*(W^2-S^2) = S^2*(P^2-Q^2)^2 := by
    linear_combination (2*P*Q*W-S*(P^2+Q^2))*h
  have n2 : (2:K[X]).coeff 0 ≠ 0 := by
    rw [← C_ofNat (R:=K) (n:=2),coeff_C_zero]
    decide
  have m : ((2*P*Q)^2).coeff 0 ≠ 0 := by
    simp only [pow_two,mul_coeff_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero n2 np) nq) (mul_ne_zero (mul_ne_zero n2 np) nq)
  have z : (P^2-Q^2).coeff 0 = 0 := by
    simp only [coeff_sub,pow_two,mul_coeff_zero,q _ np,q _ nq,sub_self]
  have x := congrArg (fun f : K[X] => f.coeff 0) e
  have y := congrArg (fun f : K[X] => f.coeff 1) e
  rw [mul_coeff_zero,mul_coeff_zero, pow_two (P^2-Q^2),mul_coeff_zero,z,mul_zero,mul_zero] at x
  have x0 := (mul_eq_zero.mp x).resolve_left m
  rw [mul_coeff_one,mul_coeff_one,pow_two (P^2-Q^2),mul_coeff_one,mul_coeff_zero,z,x0] at y
  simp only [mul_zero,zero_mul,add_zero] at y
  exact ⟨x0,(mul_eq_zero.mp y).resolve_left m⟩

def intVal (f : ℚ[X]) : Prop := ∀ z : ℤ, ∃ n : ℤ, f.eval (z:ℚ) = (n:ℚ)

lemma intVal.mul {f g : ℚ[X]} (hf : intVal f) (hg : intVal g) : intVal (f*g) := by
  intro z
  obtain ⟨a,ha⟩ := hf z
  obtain ⟨b,hb⟩ := hg z
  exact ⟨a*b, by rw [eval_mul,ha,hb,Int.cast_mul]⟩

lemma gr_eval_three {f : ℚ[X]} {F : K[X]} (gf : gr 0 0 f F) (z : ℤ) :
    residue ((f.eval ((3*z:ℤ):ℚ) - f.eval (0:ℚ)) / 3) (F.coeff 1 * (z:K)) := by
  have g : gr 0 0 f.divX F.divX := by
    intro i
    simpa [coeff_divX] using gf (i+1)
  have r := res_eval g (3*z)
  have z3 : (3:K) = 0 := by decide
  rw [Int.cast_mul (α:=K), Int.cast_ofNat, z3, zero_mul,← coeff_zero_eq_eval_zero,coeff_divX] at r
  have m := res_mul r (res_ofInt z)
  convert m using 1
  have eq := congrArg (fun x : ℚ[X] => x.eval ((3*z:ℤ):ℚ)) (divX_mul_X_add f)
  simp only [eval_add,eval_mul,eval_X,eval_C] at eq
  rw [← coeff_zero_eq_eval_zero]
  push_cast at eq ⊢
  linear_combination -eq/3

lemma cast_dvd_three {z : ℤ} (h : (z:K) = 0) : (3:ℤ) ∣ z := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp h

lemma gr_values {f : ℚ[X]} {F : K[X]} (gf : gr 0 0 f F) (z a b : ℤ)
    (ha : f.eval 0 = (a:ℚ)) (hb : f.eval ((3*z:ℤ):ℚ) = (b:ℚ)) :
    ∃ c : ℤ, b = a + 3*c ∧ (c:K) = F.coeff 1 * (z:K) := by
  have af := res_eval gf 0
  have bf := res_eval gf (3*z)
  have z3 : (3:K) = 0 := by decide
  rw [Int.cast_zero,ha,Int.cast_zero] at af
  rw [hb, Int.cast_mul,Int.cast_ofNat,z3,zero_mul] at bf
  have h : ((b-a:ℤ):K) = 0 := by
    rw [Int.cast_sub,← res_unique bf (res_ofInt b),← res_unique af (res_ofInt a),sub_self]
  obtain ⟨c,hc⟩ := cast_dvd_three h
  refine ⟨c,by omega,?_⟩
  have eg := gr_eval_three gf z
  have eq : ((b:ℚ)-a)/3 = c := by
    have l : (b:ℚ)-a=3*c := by exact_mod_cast hc
    rw [l];ring
  rw [hb,ha,eq] at eg
  exact res_unique (res_ofInt c) eg

lemma gr_rigid {f : ℚ[X]} {F : K[X]} (gf : gr 0 0 f F) (fv : intVal f)
    (h0 : F.coeff 0 = 0) (h1 : F.coeff 1 = 0) :
    ∃ δ : K, ∀ z b : ℤ, f.eval ((3*z:ℤ):ℚ) = (b:ℚ) →
      ∃ m : ℤ, b = 3*m ∧ (m:K) = δ := by
  obtain ⟨a,ha⟩ := fv 0
  rw [Int.cast_zero] at ha
  have t := res_eval gf 0
  rw [Int.cast_zero,ha,Int.cast_zero,← coeff_zero_eq_eval_zero,h0] at t
  obtain ⟨j,hj⟩ := cast_dvd_three (res_unique (res_ofInt a) t)
  refine ⟨(j:K),fun z b hb => ?_⟩
  obtain ⟨c,hc,ec⟩ := gr_values gf z a b ha hb
  exact ⟨j+c,by omega,by rw [Int.cast_add,ec,h1,zero_mul,add_zero]⟩

def spans (s L : ℚ[X]) : Prop :=
  ∀ r : K, ∃ z a b : ℤ, s.eval ((3*z:ℤ):ℚ) = (a:ℚ) ∧ (a:K) = 1 ∧
    L.eval ((3*z:ℤ):ℚ) = 4*(a:ℚ)^3+9*b ∧ (b:K) = r

lemma spans.step {s L : ℚ[X]} (h : spans s L) : spans (s*s) (s^3*L) := by
  intro r
  obtain ⟨z,a,b,ha,ea,hb,eb⟩ := h r
  refine ⟨z,a*a,a^3*b,?_,?_,?_,?_⟩
  · rw [eval_mul,ha,Int.cast_mul]
  · rw [Int.cast_mul,ea,one_mul]
  · rw [eval_mul,eval_pow,ha,hb]
    push_cast
    ring
  · rw [Int.cast_mul,Int.cast_pow,ea,eb,one_pow,one_mul]

lemma obstruction_mod {a u v w b m : ℤ} (ha : (a:K) = 1)
    (hm : w^2-a^2=3*m)
    (he : a^3+3*a*(u^2+v^2+w^2)+6*u*v*w = 4*a^3+9*b) :
    (b:K) = (m:K) * (1-(v:K)^2) := by
  have x : (a*u+v*w)^2=3*(m*(v^2-a^2)+a*b) := by
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    linear_combination a*he + 3*(v^2-a^2)*hm
  have cx : ((a*u+v*w:ℤ):K)^2=(3:K)*((m*(v^2-a^2)+a*b:ℤ):K) := by
    simpa only [Int.cast_pow, Int.cast_ofNat, Int.cast_mul] using congrArg (fun q : ℤ => (q:K)) x
  rw [show (3:K)=0 by decide,zero_mul,pow_two] at cx
  obtain ⟨j,hj⟩ := cast_dvd_three (eq_zero_of_mul_self_eq_zero cx)
  have e : 3*j^2 = m*(v^2-a^2)+a*b := by
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    rw [hj] at x
    linear_combination x
  have y := congrArg (fun r : ℤ => (r:K)) e
  push_cast at y
  rw [ha,show (3:K)=0 by decide] at y
  linear_combination -y

lemma boundary_reject {s u v w L : ℚ[X]} {S U V W : K[X]}
    (gs : gr 0 0 s S) (gw : gr 0 0 w W)
    (hs : S.coeff 0 = 1) (hu : U ≠ 0) (hz : S*(U^2+V^2)+2*U*V*W = 0)
    (sv : intVal s) (uv : intVal u) (vv : intVal v) (wv : intVal w)
    (full : spans s L) (eq : form s u v w = L) : False := by
  obtain ⟨h0,h1⟩ := boundary_tangent hs hu hz
  have gg : gr 0 0 (w^2-s^2) (W^2-S^2) := by
    simpa only [sub_eq_add_neg, mul_zero] using gr_add (gr_sq gw) (gr_neg (gr_sq gs))
  have fv : intVal (w^2-s^2) := by
    intro z
    obtain ⟨a,ha⟩ := sv z
    obtain ⟨b,hb⟩ := wv z
    exact ⟨b^2-a^2,by simp [ha,hb]⟩
  obtain ⟨δ,rigid⟩ := gr_rigid gg fv h0 h1
  have missing : ∀ d : K, ∃ r : K, ∀ y : K, r ≠ d*(1-y^2) := by decide
  obtain ⟨r,bad⟩ := missing δ
  obtain ⟨z,a,b,ha,ea,hb,eb⟩ := full r
  obtain ⟨x,hx⟩ := uv (3*z)
  obtain ⟨y,hy⟩ := vv (3*z)
  obtain ⟨t,ht⟩ := wv (3*z)
  obtain ⟨m,hm,em⟩ := rigid z (t^2-a^2) (by rw [eval_sub,eval_pow,eval_pow,ha,ht];push_cast;rfl)
  rw [← eq] at hb
  simp only [form,eval_add,eval_pow,eval_mul,eval_ofNat,ha,hx,hy,ht] at hb
  apply bad y
  rw [← eb,← em]
  exact obstruction_mod (u:=x) ea hm (by apply Int.cast_injective (α:=ℚ);push_cast;exact hb)

def boundedForm (h : ℚ[X] → ℤ) (n : ℕ) (s L : ℚ[X]) : Prop :=
  ∃ u v w : ℚ[X], intVal u ∧ intVal v ∧ intVal w ∧
    h u ≤ (n:ℤ) ∧ h v ≤ h u ∧ h w ≤ h v ∧ form s u v w = L

lemma arrange (h : ℚ[X] → ℤ) (n : ℕ) {s L u v w : ℚ[X]}
    (uv : intVal u) (vv : intVal v) (wv : intVal w)
    (hu : h u ≤ (n:ℤ)) (hv : h v ≤ (n:ℤ)) (hw : h w ≤ (n:ℤ))
    (eq : form s u v w = L) : boundedForm h n s L := by
  have step (a b c : ℚ[X]) (av : intVal a) (bv : intVal b) (cv : intVal c)
      (ha : h a ≤ (n:ℤ)) (hc : h c ≤ (n:ℤ))
      (ab : h b ≤ h a) (e : form s a b c = L) : boundedForm h n s L := by
    rcases le_total (h c) (h b) with le | le
    · exact ⟨a,b,c,av,bv,cv,ha,ab,le,e⟩
    rw [form_flip] at e
    rcases le_total (h c) (h a) with le' | le'
    · exact ⟨a,c,b,av,cv,bv,ha,le',le,e⟩
    rw [form_swap] at e
    exact ⟨c,a,b,cv,av,bv,hc,le',ab,e⟩
  rcases le_total (h v) (h u) with le | le
  · exact step u v w uv vv wv hu hw le eq
  rw [form_swap] at eq
  exact step v u w vv uv wv hv hw le eq

set_option maxHeartbeats 650000 in
lemma no_boundedForm (h : ℚ[X] → ℤ)
    (hh : (∀ f : ℚ[X], ∀ i : ℕ, f.coeff i ≠ 0 → (0:ℤ)*i - padicValRat 3 (f.coeff i) ≤ h f) ∧
    (∀ f : ℚ[X], 0 < h f → ∃ i : ℕ, f.coeff i ≠ 0 ∧ (0:ℤ)*i - padicValRat 3 (f.coeff i) = h f)) (n : ℕ)
    {s L : ℚ[X]} {S R : K[X]}
    (gs : gr 0 0 s S) (gl : gr 0 0 L R) (hs : S.coeff 0 = 1) (hd : S^3 ≠ R)
    (sv : intVal s) (full : spans s L) (node : boundedForm h n s L) : False := by
  induction n using Nat.strong_induction_on generalizing s L S R with
  | h n ih =>
    obtain ⟨u,v,w,uv,vv,wv,hu,hv,hw,eq⟩ := node
    have ns : S ≠ 0 := by rintro rfl; simp at hs
    obtain ⟨hp,hc,bal⟩ := boundary_balance 0 h hh s u v w gs ns gl hd hv hw eq
    rcases hv.eq_or_lt with same|lt
    · obtain ⟨U,V,W,nu,gw,hz⟩ := boundary_end h hh gs gl same.symm hp (by omega) eq
      exact boundary_reject gs gw hs nu hz sv uv vv wv full eq
    obtain ⟨a,b,c⟩ := boundary_drop h hh gs gl lt hw hp bal eq
    have q := gr_mul gs gs
    have r := gr_mul (gr_cube gs) gl
    have neq : (S*S)^3 ≠ S^3 * R := by
      rw [mul_pow]
      exact fun e => hd (mul_left_cancel₀ (pow_ne_zero 3 ns) e)
    have nv : intVal (-(s*u+2*v*w)) := by
      simpa only [pow_one,intVal] using retained_values s u v w 1 sv uv vv wv
    have em := form_mutate s u v w
    rw [eq] at em
    exact ih (n-1) (by omega) q r (by rw [mul_coeff_zero,hs,one_mul]) neq
      (sv.mul sv) full.step
      (arrange h (n-1) nv (sv.mul vv) (sv.mul wv) (by omega) (by omega) (by omega) em)

lemma spans_linear {s : ℚ[X]} {S : K[X]} (gs : gr 0 0 s S)
    (hs : S.coeff 0 = 1) (hu : S.coeff 1 ≠ 0)
    (sv : intVal s) (b p : ℤ) :
    spans s (C ((4+9*b):ℚ) + C ((9*p):ℚ) * X) := by
  obtain ⟨a,ha⟩ := sv 0
  rw [Int.cast_zero] at ha
  have t := res_eval gs 0
  rw [Int.cast_zero,ha,Int.cast_zero,← coeff_zero_eq_eval_zero,hs] at t
  have av := res_unique (res_ofInt a) t
  have ea : ((a-1:ℤ):K) = 0 := by rw [Int.cast_sub,av,Int.cast_one,sub_self]
  obtain ⟨j,hj⟩ := cast_dvd_three ea
  intro r
  let z : ℤ := (((b:K)-j-r)/S.coeff 1).val
  have ze : S.coeff 1 * (z:K) = (b:K)-j-r := by
    dsimp [z]
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,mul_div_cancel₀ _ hu]
  obtain ⟨y,hy⟩ := sv (3*z)
  obtain ⟨c,ec,cc⟩ := gr_values gs z a y ha hy
  let d := j+c
  have ey : y = 1+3*d := by dsimp [d];omega
  refine ⟨z,y,b+3*p*z-4*(d+3*d^2+3*d^3),hy,?_,?_,?_⟩
  · rw [ey,Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_ofNat,show (3:K)=0 by decide,
      zero_mul,add_zero]
  · rw [eval_add,eval_C,eval_mul,eval_C,eval_X,ey]
    push_cast
    ring
  · dsimp [d]
    push_cast
    rw [cc,ze,show (3:K) = 0 by decide,show (4:K) = 1 by decide]
    ring

lemma gr_simple_line (b p : ℤ) :
    gr 0 0 (C ((4+9*b):ℚ) + C ((9*p):ℚ) * X) 1 := by
  have g := gr_add (gr_int 0 (4+9*b)) (gr_mul (gr_int 0 (9*p)) (gr_var 0))
  push_cast at g
  rw [show (9:K)=0 by decide,show (4:K)=1 by decide] at g
  simpa using g

/-- On an integral trace disc with right side 4 mod 9 and slope divisible by 9,
the trace reduction has zero linear coefficient. -/
theorem trace_flat {s u v w : ℚ[X]} {S : K[X]} (gs : gr 0 0 s S) (hs : S.coeff 0 = 1)
    (sv : intVal s) (uv : intVal u) (vv : intVal v) (wv : intVal w) (b p : ℤ)
    (eq : form s u v w = C ((4+9*b):ℚ) + C ((9*p):ℚ) * X) :
    S.coeff 1 = 0 := by
  by_contra hu
  obtain ⟨h,_,hh⟩ := has_weights 0
  let n := (max (max (h u) (h v)) (h w)).toNat
  have node := arrange h n uv vv wv (by dsimp [n];omega)
    (by dsimp [n];omega) (by dsimp [n];omega) eq
  have hd : S^3 ≠ 1 := by
    intro e
    have ne : S.natDegree ≥ 1 := le_natDegree_of_ne_zero hu
    have he := congrArg natDegree e
    rw [natDegree_pow,natDegree_one] at he
    omega
  exact no_boundedForm h hh n gs (gr_simple_line b p) hs hd sv
    (spans_linear gs hs hu sv b p) node

lemma gr_two : (2:K[X]) ≠ 0 := by
  rw [← C_ofNat (R:=K) (n:=2)]
  exact C_ne_zero.mpr (by decide)

/-! ## Filtrations for fractional weights -/

section
variable {x y : ℚ} {r s : K} {e m k l t : ℤ}

theorem residue.divide (h : residue x 0) : ∃ t, residue (x/3) t := by
  obtain ⟨a,b,hb,ha,hr⟩ := h
  rw [zero_mul] at hr
  have h3 : (3:ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp hr.symm
  obtain ⟨c,rfl⟩ := h3
  refine ⟨(c:K)/(b:K),c,b,hb,?_,div_mul_cancel₀ _ hb⟩
  push_cast at ha
  linarith

/-- A coefficient in filtration degree k, with specified initial value r.
The uniformizer 3 has degree e. -/
def Slot (e k : ℤ) (x : ℚ) (r : K) : Prop :=
  ∃ (t : ℤ) (u : ℚ) (v : K), k ≤ e*t ∧ residue u v ∧
    x = (3:ℚ)^t*u ∧ r = if k = e*t then v else 0

theorem Slot.zero (he : 0 < e) (k : ℤ) : Slot e k 0 0 := by
  refine ⟨max k 0,0,0,?_,res_zero,by simp,by simp⟩
  have h := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ e by omega) (le_max_right k 0)
  omega

theorem Slot.atZero (h : Slot e k 0 r) : r = 0 := by
  obtain ⟨t,u,v,_,hr,hu,rfl⟩ := h
  have h0 : u = 0 := (mul_eq_zero.mp hu.symm).resolve_left (zpow_ne_zero _ (by norm_num))
  subst u
  simp [res_atZero hr]

theorem Slot.lower (h : Slot e k x r) (hl : l < k) : Slot e l x 0 := by
  obtain ⟨t,u,v,ht,hu,hx,_⟩ := h
  exact ⟨t,u,v,hl.le.trans ht,hu,hx,by rw [if_neg (hl.trans_le ht).ne]⟩

theorem Slot.raise (he : 0 < e) (h : Slot e k x 0) : ∃ s, Slot e (k+1) x s := by
  obtain ⟨t,u,v,ht,hu,hx,hv⟩ := h
  rcases ht.eq_or_lt with eq | lt
  · rw [if_pos eq] at hv
    subst v
    obtain ⟨w,hw⟩ := hu.divide
    refine ⟨_,t+1,u/3,w,?_,hw,?_,rfl⟩
    · rw [mul_add]; omega
    · rw [hx,zpow_add₀ (by norm_num : (3:ℚ) ≠ 0)]
      ring
  · exact ⟨_,t,u,v,by omega,hu,hx,rfl⟩

theorem Slot.neg (h : Slot e k x r) : Slot e k (-x) (-r) := by
  obtain ⟨t,u,v,ht,hu,rfl,rfl⟩ := h
  exact ⟨t,-u,-v,ht,res_neg hu,by ring,by split <;> simp⟩

theorem Slot.align (he : 0 < e) {i j : ℤ} (le : i ≤ j)
    (hv : residue y s) (hk : k ≤ e*i) :
    ∃ u v, residue u v ∧ (3:ℚ)^j*y = (3:ℚ)^i*u ∧
      (if k = e*j then s else 0) = if k = e*i then v else 0 := by
  rcases le.eq_or_lt with h | h
  · subst j
    exact ⟨y,s,hv,rfl,rfl⟩
  · have ne := (hk.trans_lt (mul_lt_mul_of_pos_left h he)).ne
    refine ⟨(3:ℚ)^(j-i)*y,0,by simpa using res_mul (res_power (sub_pos.mpr h)) hv,?_,by simp [ne]⟩
    rw [← mul_assoc,← zpow_add₀ (by norm_num : (3:ℚ) ≠ 0),add_sub_cancel]

theorem Slot.add (he : 0 < e) (h : Slot e k x r) (g : Slot e k y s) :
    Slot e k (x+y) (r+s) := by
  obtain ⟨i,u,a,hi,hu,rfl,rfl⟩ := h
  obtain ⟨j,v,b,hj,hv,rfl,rfl⟩ := g
  have hq : k ≤ e*(min i j) := by rcases le_total i j with l|l
                                  · rwa [min_eq_left l]
                                  · rwa [min_eq_right l]
  obtain ⟨x',a',ha,ea,za⟩ := Slot.align he (min_le_left i j) hu hq
  obtain ⟨y',b',hb,eb,zb⟩ := Slot.align he (min_le_right i j) hv hq
  exact ⟨min i j,x'+y',a'+b',hq,res_add ha hb,by rw [ea,eb,mul_add],
    by rw [za,zb]; split <;> simp⟩

theorem Slot.mul (h : Slot e k x r) (g : Slot e l y s) :
    Slot e (k+l) (x*y) (r*s) := by
  obtain ⟨i,u,a,hi,hu,rfl,rfl⟩ := h
  obtain ⟨j,v,b,hj,hv,rfl,rfl⟩ := g
  refine ⟨i+j,u*v,a*b,by rw [mul_add]; omega,res_mul hu hv,?_,?_⟩
  · rw [zpow_add₀ (by norm_num : (3:ℚ) ≠ 0)]
    ring
  · rw [mul_add]
    split_ifs <;> first | rfl | exact False.elim (by omega) | simp

theorem Slot.sum {α : Type} (he : 0 < e) (A : Finset α) (u : α → ℚ) (v : α → K)
    (H : ∀ i ∈ A, Slot e k (u i) (v i)) :
    Slot e k (∑ i ∈ A, u i) (∑ i ∈ A, v i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using Slot.zero he k
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact Slot.add he (H i (by simp)) (ih (fun j hj => H j (by simp [hj])))

/-- Initial form of weight k for a rational polynomial, giving X weight m. -/
def Gr (e m k : ℤ) (p : ℚ[X]) (P : K[X]) : Prop :=
  ∀ i : ℕ, Slot e (k-m*i) (p.coeff i) (P.coeff i)

variable {p q : ℚ[X]} {P Q : K[X]}

theorem Gr.realize (he : 0 < e)
    (h : ∀ i : ℕ, ∃ z, Slot e (k-m*i) (p.coeff i) z) :
    ∃ R, Gr e m k p R := by
  classical
  choose z hz using h
  refine ⟨∑ i ∈ p.support, monomial i (z i),?_⟩
  intro j
  rw [finsetSum_coeff]
  by_cases hj : j ∈ p.support
  · simpa [coeff_monomial,hj] using hz j
  · have heq : p.coeff j = 0 := by simpa using hj
    rw [heq]
    simpa [coeff_monomial,hj] using Slot.zero he (k-m*j)

theorem Gr.zero (he : 0 < e) (m k : ℤ) : Gr e m k 0 0 := by
  intro i
  simpa using Slot.zero he (k-m*i)

theorem Gr.atZero (h : Gr e m k 0 P) : P = 0 := by
  ext i
  have a := h i
  rw [coeff_zero] at a
  rw [a.atZero,coeff_zero]

theorem Gr.initConst (h : Gr e m k p P) (hp : p.coeff 0 = 0) : P.coeff 0 = 0 := by
  have a := h 0
  rw [hp] at a
  exact a.atZero

theorem Gr.lower (h : Gr e m k p P) (hl : l < k) : Gr e m l p 0 := by
  intro i
  rw [coeff_zero]
  exact (h i).lower (by omega)

theorem Gr.raise (h : Gr e m k p 0) (he : 0 < e) : ∃ R, Gr e m (k+1) p R := by
  apply Gr.realize he
  intro i
  have a := h i
  rw [coeff_zero] at a
  rw [show k+1-m*i = k-m*i+1 by ring]
  exact Slot.raise he a

theorem Gr.neg (h : Gr e m k p P) : Gr e m k (-p) (-P) := by
  intro i
  rw [coeff_neg,coeff_neg]
  exact (h i).neg

theorem Gr.add (h : Gr e m k p P) (g : Gr e m k q Q) (he : 0 < e) :
    Gr e m k (p+q) (P+Q) := by
  intro i
  rw [coeff_add,coeff_add]
  exact Slot.add he (h i) (g i)

theorem Gr.sub (h : Gr e m k p P) (g : Gr e m k q Q) (he : 0 < e) :
    Gr e m k (p-q) (P-Q) := by
  simpa [sub_eq_add_neg] using h.add g.neg he

theorem Gr.unique (h : Gr e m k p P) (g : Gr e m k p Q) (he : 0 < e) : P = Q := by
  have h' := h.sub g he
  rw [sub_self] at h'
  exact sub_eq_zero.mp h'.atZero

theorem Gr.mul (h : Gr e m k p P) (g : Gr e m l q Q) (he : 0 < e) :
    Gr e m (k+l) (p*q) (P*Q) := by
  intro i
  rw [coeff_mul,coeff_mul]
  apply Slot.sum he
  rintro ⟨a,b⟩ hij
  have hij' : a+b=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  subst i
  rw [show k+l-m*((a+b:ℕ):ℤ) = (k-m*a)+(l-m*b) by push_cast; ring]
  exact (h a).mul (g b)

theorem Gr.sq (h : Gr e m k p P) (he : 0 < e) : Gr e m (2*k) (p^2) (P^2) := by
  simpa only [two_mul,pow_two] using h.mul h he

theorem Gr.cube (h : Gr e m k p P) (he : 0 < e) : Gr e m (3*k) (p^3) (P^3) := by
  rw [show 3*k=2*k+k by ring, pow_succ, pow_succ]
  exact (h.sq he).mul h he

theorem Gr.const (he : 0 < e) (m : ℤ) (h : Slot e k x r) :
    Gr e m k (C x) (C r) := by
  intro i
  rw [coeff_C,coeff_C]
  split
  · subst i
    simpa using h
  · exact Slot.zero he _

theorem Gr.int (he : 0 < e) (m a : ℤ) :
    Gr e m 0 (C (a:ℚ)) (C (a:K)) := by
  apply Gr.const he
  exact ⟨0,a,a,by simp,res_ofInt a,by simp,by simp⟩

theorem Gr.three (he : 0 < e) (m : ℤ) : Gr e m e 3 1 := by
  have h : Slot e e 3 1 := ⟨1,1,1,by simp,by simpa using res_ofInt 1,by simp,by simp⟩
  simpa only [C_ofNat, map_one] using Gr.const he m h

theorem Gr.varX (he : 0 < e) (m : ℤ) : Gr e m m X X := by
  intro i
  rw [coeff_X,coeff_X]
  split
  · subst i
    exact ⟨0,1,1,by simp,by simpa using res_ofInt 1,by simp,by simp⟩
  · exact Slot.zero he _

theorem Slot.bound (hx : x ≠ 0) (h : k ≤ e * padicValRat 3 x) : ∃ z, Slot e k x z := by
  obtain ⟨u,v,_,hr,hx'⟩ := rationalUnit hx
  exact ⟨_,_,_,_,h,hr,hx',rfl⟩

theorem Slot.strict (hx : x ≠ 0) (h : k < e * padicValRat 3 x) : Slot e k x 0 := by
  obtain ⟨u,v,_,hr,hx'⟩ := rationalUnit hx
  exact ⟨_,_,_,h.le,hr,hx',by rw [if_neg h.ne]⟩

theorem Slot.witness (he : 0 < e) (hx : x ≠ 0) (h : k = e * padicValRat 3 x)
    (g : Slot e k x r) : r ≠ 0 := by
  obtain ⟨u,v,hv,hr,hx'⟩ := rationalUnit hx
  have j : Slot e k x v := ⟨_,_,_,h.le,hr,hx',by rw [if_pos h]⟩
  have l := Slot.add he g j.neg
  rw [add_neg_cancel] at l
  rwa [sub_eq_zero.mp (show r-v=0 by simpa [sub_eq_add_neg] using l.atZero)]

theorem noLine (S : K[X]) (v : K) (hv : v ≠ 0) (h : S^3+S = C v * X) : False := by
  have deg := congrArg natDegree h
  rw [natDegree_mul (C_ne_zero.mpr hv) X_ne_zero,natDegree_C,natDegree_X] at deg
  by_cases hz : S.natDegree = 0
  · have := natDegree_add_le (S^3) S
    rw [deg,natDegree_pow,hz] at this
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_pow];omega),
        natDegree_pow] at deg
    omega

end

section
variable {e m k l : ℤ} {x : ℚ} {r : K} {f : ℚ[X]} {F : K[X]}

lemma Slot.base (h : residue x r) (e : ℤ) : Slot e 0 x r :=
  ⟨0,x,r,by simp,h,by simp,by simp⟩

lemma Slot.unique (he : 0 < e) {s : K} (h : Slot e k x r) (g : Slot e k x s) :
    r = s := by
  have d := Slot.add he h g.neg
  rw [add_neg_cancel] at d
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using d.atZero)

lemma Gr.head (hf : Gr e m 0 f F) (he : 0 < e) (hr : residue (f.coeff 0) r) :
    F.coeff 0 = r := by
  have a := hf 0
  simp only [Nat.cast_zero,mul_zero,sub_zero] at a
  exact Slot.unique he a (Slot.base hr _)

lemma Gr.obtain (he : 0 < e) (p : ℚ[X])
    (hb : ∀ i : ℕ, p.coeff i ≠ 0 → k ≤ e * padicValRat 3 (p.coeff i) + m*i) :
    ∃ P, Gr e m k p P := by
  apply Gr.realize he
  intro i
  by_cases hz : p.coeff i = 0
  · rw [hz]
    exact ⟨_,Slot.zero he _⟩
  exact Slot.bound hz (sub_le_iff_le_add.mpr (hb i hz))

def Tops (e m : ℤ) (h : ℚ[X] → ℤ) : Prop :=
  ∀ f, 0 ≤ h f ∧ ∃ F, Gr e m (-(h f)) f F ∧ (0 < h f → F ≠ 0)

lemma has_tops (he : 0 < e) (m : ℤ) : ∃ h, Tops e m h := by
  classical
  suffices ∀ f : ℚ[X], ∃ d : ℤ, 0 ≤ d ∧ ∃ F, Gr e m (-d) f F ∧ (0 < d → F ≠ 0) by
    choose h hh using this
    exact ⟨h,hh⟩
  intro f
  let a (i : ℕ) := -(e*padicValRat 3 (f.coeff i)+m*i)
  let A := insert (0:ℤ) (f.support.image a)
  obtain ⟨d,hd,top⟩ := Finset.exists_max_image A id
    (show A.Nonempty from ⟨0,Finset.mem_insert_self _ _⟩)
  have le (i : ℕ) (hi : f.coeff i ≠ 0) : a i ≤ d :=
    top _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (mem_support_iff.mpr hi)))
  obtain ⟨F,g⟩ := Gr.obtain (k:= -d) (m:=m) he f (fun i hi => by
    have t := le i hi
    unfold a at t
    omega)
  refine ⟨d,top 0 (Finset.mem_insert_self _ _),F,g,?_⟩
  intro dp
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hd).resolve_left dp.ne')
  have nz := Slot.witness he (mem_support_iff.mp hi)
    (show -d - m*i = e * padicValRat 3 (f.coeff i) from by unfold a at eq; omega) (g i)
  exact fun z => nz (by rw [z,coeff_zero])

variable {h : ℚ[X] → ℤ}

lemma Tops.lt (t : Tops e m h) (he : 0 < e) (kp : 0 < k)
    (g : Gr e m (-k) f 0) : h f < k := by
  obtain ⟨F,hf,n⟩ := (t f).2
  by_contra! le
  apply n (kp.trans_le le)
  rcases le.eq_or_lt with l|l
  · rw [l] at g
    exact hf.unique g he
  exact hf.unique (g.lower (by omega)) he

lemma Tops.attained (t : Tops e m h) (he : 0 < e)
    (g : Gr e m (-k) f F) (nz : F ≠ 0) : k ≤ h f := by
  obtain ⟨G,hf,_⟩ := (t f).2
  by_contra! l
  exact nz (g.unique (hf.lower (by omega)) he)

lemma Tops.ints (t : Tops e m h) (f : ℚ[X]) (z : h f ≤ 0) : ∃ F, Gr e m 0 f F := by
  obtain ⟨hn,F,g,_⟩ := t f
  rw [le_antisymm z hn,neg_zero] at g
  exact ⟨F,g⟩

end

/-! ## Vieta descent at the central residue -/

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}

noncomputable def tern (s u v w : ℚ[X]) := s*(u^2+v^2+w^2)+2*u*v*w

lemma tern_identity (s u v w : ℚ[X]) : form s u v w = s^3 + 3*tern s u v w := by
  unfold form tern
  ring

lemma tern_mutate (s u v w : ℚ[X]) :
    tern (s*s) (-(s*u+2*v*w)) (s*v) (s*w) = s^3*tern s u v w := by
  unfold tern
  ring

lemma Gr.two (he : 0 < e) (m : ℤ) : Gr e m 0 2 2 := by
  simpa only [Int.cast_ofNat,C_ofNat] using Gr.int he m 2

lemma Gr.triple (he : 0 < e) {a b c : ℤ}
    (gu : Gr e m a u U) (gv : Gr e m b v V) (gw : Gr e m c w W) :
    Gr e m (a+b+c) (2*u*v*w) (2*U*V*W) := by
  simpa only [zero_add] using (((Gr.two he m).mul gu he).mul gv he).mul gw he

lemma Gr.square_sum (he : 0 < e) {a b c : ℤ}
    (gu : Gr e m a u U) (gv : Gr e m b v V) (gw : Gr e m c w W)
    (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ Z, Gr e m (2*a) (u^2+v^2+w^2) Z ∧ (U ≠ 0 → a < c → Z ≠ 0) := by
  rcases hab.eq_or_lt with rfl|hlt
  · have t := (gu.sq he).add (gv.sq he) he
    rcases hbc.eq_or_lt with rfl|h
    · exact ⟨_,t.add (gw.sq he) he,fun _ ht => (lt_irrefl _ ht).elim⟩
    · refine ⟨_,t.add ((gw.sq he).lower (by omega)) he,fun hn _ => ?_⟩
      rw [add_zero]
      exact gr_pair hn
  · refine ⟨_,((gu.sq he).add ((gv.sq he).lower (by omega)) he).add
      ((gw.sq he).lower (by omega)) he,fun hn _ => ?_⟩
    rw [add_zero,add_zero]
    exact pow_ne_zero _ hn

lemma tern_balance (he : 0 < e) (t : Tops e m h)
    (gs : Gr e m 0 s S) (ns : S ≠ 0) {R : K[X]} (g : Gr e m (-1) (tern s u v w) R)
    (hu : 0 < h u) (hv : h v ≤ h u) (hw : h w ≤ h v) :
    0 < h v ∧ h u = h v + h w := by
  obtain ⟨_,U,gu,nu⟩ := t u
  obtain ⟨_,V,gv,nv⟩ := t v
  obtain ⟨hh,W,gw,nw⟩ := t w
  obtain ⟨Z,gz,nz⟩ := Gr.square_sum he gu gv gw (by omega) (by omega)
  have a := gs.mul gz he
  rw [zero_add] at a
  have b := Gr.triple he gu gv gw
  unfold tern at g
  rcases lt_trichotomy (2 * -h u) (-h u + -h v + -h w) with lo | same | hi
  · have d := (a.add (b.lower lo) he).unique (g.lower (by omega)) he
    rw [add_zero] at d
    exact False.elim (mul_ne_zero ns (nz (nu hu) (by omega)) d)
  · omega
  · have d := ((a.lower hi).add b he).unique (g.lower (by omega)) he
    rw [zero_add] at d
    exact False.elim (mul_ne_zero (mul_ne_zero (mul_ne_zero gr_two (nu hu))
      (nv (by omega))) (nw (by omega)) d)

end

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}

lemma tern_tie (he : 0 < e) (t : Tops e m h)
    (gs : Gr e m 0 s S) (hs : S.coeff 0 = 1) {R : K[X]}
    (g : Gr e m (-1) (tern s u v w) R)
    (pp : 0 < h u) (hv : h v = h u) (hw : h w = 0)
    (z : residue (w.coeff 0) 0) : False := by
  obtain ⟨_,U,gu,nu⟩ := t u
  obtain ⟨_,V,gv,_⟩ := t v
  obtain ⟨W,gw⟩ := t.ints w hw.le
  rw [hv] at gv
  have a := gs.mul (((gu.sq he).add (gv.sq he) he).add ((gw.sq he).lower
    (by omega)) he) he
  have b := Gr.triple he gu gv gw
  rw [zero_add,add_zero] at a
  rw [add_zero,← two_mul] at b
  unfold tern at g
  have hz := (a.add b he).unique (g.lower (by omega)) he
  have q := (boundary_tangent hs (nu pp) hz).1
  rw [coeff_sub,pow_two,pow_two,mul_coeff_zero,mul_coeff_zero,gw.head he z,hs,
    zero_mul,one_mul,sub_eq_zero] at q
  exact zero_ne_one q

lemma tern_drop (he : 0 < e) (t : Tops e m h)
    (gs : Gr e m 0 s S) (ns : S ≠ 0) {R : K[X]}
    (g : Gr e m (-1) (tern s u v w) R)
    (hp : 0 < h v) (hv : h v < h u) (hw : h w ≤ h v) (bal : h u = h v + h w) :
    h (-(s*u+2*v*w)) < h u ∧ h (s*v) < h u ∧ h (s*w) < h u ∧ 0 < h (s*v) := by
  obtain ⟨_,U,gu,nu⟩ := t u
  obtain ⟨_,V,gv,nv⟩ := t v
  obtain ⟨_,W,gw,_⟩ := t w
  have a := gs.mul (((gu.sq he).add ((gv.sq he).lower (by omega)) he).add
    ((gw.sq he).lower (by omega)) he) he
  rw [zero_add,add_zero,add_zero] at a
  have b := Gr.triple he gu gv gw
  rw [show -h u + -h v + -h w = 2 * -h u by omega] at b
  unfold tern at g
  have d := (a.add b he).unique (g.lower (by omega)) he
  have z : S*U+2*V*W=0 := by
    apply mul_right_cancel₀ (nu (hp.trans hv))
    linear_combination d
  have f := ((Gr.two he m).mul gv he).mul gw he
  rw [zero_add,show -h v + -h w = -h u by omega] at f
  have y := gs.mul gu he
  rw [zero_add] at y
  have q := (y.add f he).neg
  rw [z,neg_zero] at q
  have a1 := gs.mul gv he
  rw [zero_add] at a1
  exact ⟨t.lt he (hp.trans hv) q,t.lt he (by omega) (a1.lower (by omega)),
    t.lt he (by omega) ((gs.mul gw he).lower (by omega)),
    hp.trans_le (t.attained he a1 (mul_ne_zero ns (nv hp)))⟩

end

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}

lemma sort_three {α β : Type} [LinearOrder β] {P : α → α → α → Prop}
    (f : α → β) (swap : ∀ x y z, P x y z → P y x z) (flip : ∀ x y z, P x y z → P x z y)
    {u v w} (p : P u v w) : ∃ x y z, P x y z ∧ f y ≤ f x ∧ f z ≤ f y := by
  have ins (a b c) (e : P a b c) (l : f b ≤ f a) :
      ∃ x y z, P x y z ∧ f y ≤ f x ∧ f z ≤ f y := by
    rcases le_total (f c) (f b) with h|h
    · exact ⟨a,b,c,e,l,h⟩
    have h' := flip _ _ _ e
    rcases le_total (f c) (f a) with g|g
    · exact ⟨a,c,b,h',g,h⟩
    exact ⟨c,a,b,swap _ _ _ h',g,l⟩
  rcases le_total (f v) (f u) with h|h
  · exact ins _ _ _ p h
  exact ins _ _ _ (swap _ _ _ p) h

def candidate (e m : ℤ) (h : ℚ[X] → ℤ) (n : ℕ) (s u v w : ℚ[X]) : Prop :=
  residue (u.coeff 0) 0 ∧ residue (v.coeff 0) 0 ∧ residue (w.coeff 0) 0 ∧
    h u ≤ n ∧ h v ≤ n ∧ h w ≤ n ∧ (0 < h u ∨ 0 < h v ∨ 0 < h w) ∧
    ∃ R, Gr e m (-1) (tern s u v w) R

lemma candidate.reorder {n : ℕ} (x : candidate e m h n s u v w) :
    ∃ a b c, candidate e m h n s a b c ∧ h b ≤ h a ∧ h c ≤ h b := by
  refine sort_three (P:=candidate e m h n s) h ?_ ?_ x
  · rintro a b c ⟨ra,rb,rc,ha,hb,hc,pos,R,g⟩
    refine ⟨rb,ra,rc,hb,ha,hc,by omega,R,?_⟩
    rwa [show tern s b a c = tern s a b c by unfold tern; ring]
  · rintro a b c ⟨ra,rb,rc,ha,hb,hc,pos,R,g⟩
    refine ⟨ra,rc,rb,ha,hc,hb,by omega,R,?_⟩
    rwa [show tern s a c b = tern s a b c by unfold tern; ring]

lemma zero_prod {p q : ℚ[X]} {t : K}
    (hp : residue (p.coeff 0) t) (hq : residue (q.coeff 0) 0) :
    residue ((p*q).coeff 0) 0 := by
  rw [mul_coeff_zero]
  simpa only [mul_zero] using res_mul hp hq

lemma zero_mutant (rs : residue (s.coeff 0) 1) (ru : residue (u.coeff 0) 0)
    (rv : residue (v.coeff 0) 0) (rw' : residue (w.coeff 0) 0) :
    residue ((-(s*u+2*v*w)).coeff 0) 0 := by
  have r : residue ((2:ℚ[X]).coeff 0) 2 := by
    rw [← C_ofNat (R:=ℚ) (n:=2),coeff_C_zero]
    simpa using res_ofInt 2
  rw [coeff_neg,coeff_add]
  simpa only [neg_zero,zero_add] using
    res_neg (res_add (zero_prod rs ru) (zero_prod (zero_prod r rv) rw'))

end

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}

lemma no_candidate (he : 0 < e) (t : Tops e m h) (n : ℕ)
    (gs : Gr e m 0 s S) (rs : residue (s.coeff 0) 1)
    (bad : candidate e m h n s u v w) : False := by
  induction n generalizing s u v w S with
  | zero =>
    obtain ⟨_,_,_,a,b,c,d,_⟩ := bad
    omega
  | succ n ih =>
    obtain ⟨u,v,w,⟨ru,rv,rw',cap,_,_,pos,R,g⟩,hv,hw⟩ := bad.reorder
    have pp : 0 < h u := by omega
    have hs := gs.head he rs
    have ns : S ≠ 0 := by intro z; simp [z] at hs
    obtain ⟨hp,bal⟩ := tern_balance he t gs ns g pp hv hw
    rcases hv.eq_or_lt with first|lt
    · exact tern_tie he t gs hs g pp first (by omega) rw'
    obtain ⟨a,b,c,d⟩ := tern_drop he t gs ns g hp lt hw bal
    have sq := gs.mul gs he
    have cub := (gs.cube he).mul g he
    have rs' : residue ((s*s).coeff 0) 1 := by
      rw [mul_coeff_zero]
      simpa only [mul_one] using res_mul rs rs
    exact ih (u:=-(s*u+2*v*w)) (v:=s*v) (w:=s*w) sq rs'
      ⟨zero_mutant rs ru rv rw',zero_prod rs rv,zero_prod rs rw',by omega,by omega,
       by omega,Or.inr (Or.inl d),_,by rw [tern_mutate]; exact cub⟩

/-- Poles in the three signed coordinates are impossible if the trace is a
unit at the origin, all signed constants vanish there, and the ternary
expression has filtration degree at least -1. -/
theorem signed_regular (he : 0 < e) (gs : Gr e m 0 s S)
    (rs : residue (s.coeff 0) 1) (ru : residue (u.coeff 0) 0)
    (rv : residue (v.coeff 0) 0) (rw' : residue (w.coeff 0) 0)
    {R : K[X]} (g : Gr e m (-1) (tern s u v w) R) :
    ∃ U V W, Gr e m 0 u U ∧ Gr e m 0 v V ∧ Gr e m 0 w W ∧
      U.coeff 0 = 0 ∧ V.coeff 0 = 0 ∧ W.coeff 0 = 0 := by
  obtain ⟨h,t⟩ := has_tops he m
  have none : ¬ (0 < h u ∨ 0 < h v ∨ 0 < h w) := by
    intro yes
    apply no_candidate he t ((max (h u) (max (h v) (h w))).toNat) gs rs (u:=u) (v:=v) (w:=w)
    exact ⟨ru,rv,rw',by omega,by omega,by omega,yes,R,g⟩
  obtain ⟨U,gu⟩ := t.ints u (by omega)
  obtain ⟨V,gv⟩ := t.ints v (by omega)
  obtain ⟨W,gw⟩ := t.ints w (by omega)
  exact ⟨U,V,W,gu,gv,gw,gu.head he ru,gv.head he rv,gw.head he rw'⟩

lemma Gr.ternary (he : 0 < e) (gs : Gr e m 0 s S)
    (gu : Gr e m 0 u U) (gv : Gr e m 0 v V) (gw : Gr e m 0 w W) :
    Gr e m 0 (tern s u v w) (S*(U^2+V^2+W^2)+2*U*V*W) := by
  exact (gs.mul (((gu.sq he).add (gv.sq he) he).add (gw.sq he) he) he).add
    (Gr.triple he gu gv gw) he

end

/-! ## Zero Markoff equation over the residue field -/

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}

lemma based_positive (u : K[X]) (z : u.coeff 0 = 0) (n : u ≠ 0) : 0 < u.natDegree := by
  by_contra! d
  have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero d)
  rw [z,map_zero] at eq
  exact n eq

def Branch (n : ℕ) (u v w : K[X]) : Prop :=
  u.coeff 0 = 0 ∧ v.coeff 0 = 0 ∧ w.coeff 0 = 0 ∧
  u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
  u.natDegree ≤ n ∧ v.natDegree ≤ n ∧ w.natDegree ≤ n ∧
  u^2+v^2+w^2 = u*v*w

lemma no_branch {U V W : K[X]} (n : ℕ) (br : Branch n U V W) : False := by
  have flip (f g h : K[X]) (b : Branch n f g h) : Branch n f h g := by
    obtain ⟨a,c,d,l,o,p,q,r,s',eq⟩ := b
    exact ⟨a,d,c,l,p,o,q,s',r,by linear_combination eq⟩
  have sw (f g h : K[X]) (b : Branch n f g h) : Branch n g f h := by
    obtain ⟨a,c,d,l,o,p,q,r,s',eq⟩ := b
    exact ⟨c,a,d,o,l,p,r,q,s',by linear_combination eq⟩
  obtain ⟨a,b,c,⟨za,zb,zc,na,nb,nc,da,_,_,eq⟩,ba,cb⟩ :=
    sort_three natDegree sw flip br
  have pc := based_positive c zc nc
  have bound : a.natDegree + b.natDegree + c.natDegree ≤ 2*a.natDegree := by
    have d := natDegree_add_le (a^2+b^2) (c^2)
    have f := natDegree_add_le (a^2) (b^2)
    rw [eq,natDegree_mul (mul_ne_zero na nb) nc,natDegree_mul na nb,natDegree_pow] at d
    rw [natDegree_pow,natDegree_pow] at f
    omega
  let m := b*c-a
  have em : a*m = b^2+c^2 := by
    dsimp only [m]
    linear_combination -eq
  have nm : m ≠ 0 := by
    intro zero
    exact gr_pair nb (by rw [← em,zero,mul_zero])
  have dm : m.natDegree < a.natDegree := by
    have h := natDegree_add_le (b^2) (c^2)
    rw [← em,natDegree_mul na nm,natDegree_pow,natDegree_pow] at h
    omega
  have e : m^2+b^2+c^2 = m*b*c := by
    unfold m
    linear_combination eq
  exact no_branch (n-1) (U:=m) (V:=b) (W:=c)
    ⟨by simp [m,mul_coeff_zero,za,zb],zb,zc,nm,nb,nc,by omega,by omega,by omega,e⟩
termination_by n
decreasing_by omega

lemma markoff_zero (zu : U.coeff 0 = 0) (zv : V.coeff 0 = 0) (zw : W.coeff 0 = 0)
    (eq : (1:K[X])*(U^2+V^2+W^2)+2*U*V*W = 0) : U = 0 ∧ V = 0 ∧ W = 0 := by
  have h : U^2+V^2+W^2 = U*V*W := by
    rw [show (2:K[X]) = -1 from by
      rw [← C_ofNat (R:=K) (n:=2),show (2:K) = -1 by decide,map_neg,map_one]] at eq
    linear_combination eq
  have two (a b : K[X]) (hh : a^2+b^2 = 0) : a = 0 ∧ b = 0 := by
    have z : a = 0 := by by_contra nn; exact gr_pair nn hh
    simp [z] at hh
    exact ⟨z,hh⟩
  by_cases nu : U = 0
  · simp [nu] at h
    exact ⟨nu,two V W h⟩
  by_cases nv : V = 0
  · simp [nv] at h
    exact (gr_pair nu h).elim
  by_cases nw : W = 0
  · simp [nw] at h
    exact (gr_pair nu h).elim
  exact (no_branch (max U.natDegree (max V.natDegree W.natDegree))
    (U:=U) (V:=V) (W:=W) ⟨zu,zv,zw,nu,nv,nw,by omega,by omega,by omega,h⟩).elim

end

/-! ## The trace on the central disc -/

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

def Based (s u v w : ℚ[X]) : Prop :=
  residue (s.coeff 0) 1 ∧ residue (u.coeff 0) 0 ∧ residue (v.coeff 0) 0 ∧ residue (w.coeff 0) 0

lemma Gr.trace_const (he : 0 < e) (m : ℤ) (rs : residue (s.coeff 0) 1) :
    Gr e m 0 (C (s.coeff 0)) 1 := by
  simpa only [map_one] using Gr.const he m (Slot.base rs _)

lemma Gr.scale_div (he : 0 < e) (g : Gr e m k (3*l) L) :
    Gr e m (k-e) l L := by
  have one : Gr e m (-e) (C ((3:ℚ)^(-1:ℤ))) 1 := by
    rw [← (map_one (C : K →+* K[X]))]
    apply Gr.const he
    exact ⟨-1,1,1,by simp,by simpa using res_ofInt 1,by simp,by simp⟩
  have h := g.mul one he
  rw [mul_one, mul_comm (3*l),← mul_assoc, zpow_neg_one] at h
  rw [sub_eq_add_neg]
  rw [← C_ofNat (R:=ℚ) (n:=3), ← map_mul, inv_mul_cancel₀ (by norm_num),
    map_one,one_mul] at h
  exact h

lemma Gr.signed_zero (he : 0 < e) (gs : Gr e m 0 s 1)
    (origin : Based s u v w) (g : Gr e m 0 (tern s u v w) 0) :
    ∃ R, Gr e m 2 (tern s u v w) R := by
  obtain ⟨rs,ru,rv,rw'⟩ := origin
  obtain ⟨U,V,W,gu,gv,gw,zu,zv,zw⟩ :=
    signed_regular he gs rs ru rv rw' (g.lower (show (-1:ℤ) < 0 by decide))
  have eq := (Gr.ternary he gs gu gv gw).unique g he
  obtain ⟨rfl,rfl,rfl⟩ := markoff_zero zu zv zw eq
  obtain ⟨A,ga⟩ := gu.raise he
  obtain ⟨B,gb⟩ := gv.raise he
  obtain ⟨D,gd⟩ := gw.raise he
  have q := gs.mul (((ga.sq he).add (gb.sq he) he).add (gd.sq he) he) he
  exact ⟨_,q.add ((Gr.triple he ga gb gd).lower (by decide)) he⟩

lemma Gr.form_small (he : 0 < e) (gs : Gr e m 0 s 1)
    (origin : Based s u v w) {R : K[X]} (g : Gr e m (e+1) (3*tern s u v w) R) :
    R = 0 := by
  have d := Gr.scale_div he g
  rw [show e+1-e=1 by omega] at d
  obtain ⟨Z,hz⟩ := Gr.signed_zero he gs origin (d.lower (by decide))
  exact g.unique (((Gr.three he m).mul hz he).lower (by omega)) he

end

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

noncomputable def gap (s : ℚ[X]) := s-C (s.coeff 0)
noncomputable def motion (b p : ℤ) : ℚ[X] := 3*3*C (b:ℚ) + 3*C (p:ℚ)*X
def Center (s u v w : ℚ[X]) (b p : ℤ) : Prop :=
  Based s u v w ∧ (p:K) ≠ 0 ∧ form s u v w = C (s.coeff 0)^3 + motion b p

lemma gap_zero (s : ℚ[X]) : (gap s).coeff 0 = 0 := by
  simp [gap]

lemma gap_restore (s : ℚ[X]) : C (s.coeff 0)+gap s = s := by
  unfold gap
  abel

lemma gap_high (s : ℚ[X]) {j : ℕ} (hj : j ≠ 0) : (gap s).coeff j = s.coeff j := by
  simp [gap,coeff_C,hj]

lemma Center.split (h : Center s u v w b p) :
    3*tern s u v w = motion b p - ((gap s)^3 + 3*C (s.coeff 0)*gap s^2 +
        3*C (s.coeff 0)^2*gap s) := by
  have eq := h.2.2
  rw [tern_identity] at eq
  unfold gap
  linear_combination eq

lemma Center.recover (h : Center s u v w b p)
    (he : 0 < e) (hg : Gr e m k (gap s) L) (hk : 0 < k) : Gr e m 0 s 1 := by
  have q := (Gr.trace_const he m h.1.1).add (hg.lower hk) he
  rwa [gap_restore,add_zero] at q

lemma motion_one (b p : ℤ) : Gr 1 1 2 (motion b p) (C (b:K)+C (p:K)*X) := by
  have he : (0:ℤ) < 1 := by decide
  have g := Gr.three he 1
  have c := (g.mul g he).mul (Gr.int he 1 b) he
  have x := (g.mul (Gr.int he 1 p) he).mul (Gr.varX he 1) he
  have t := c.add x he
  simp only [one_mul] at t
  exact t

lemma child_step (cen : Center s u v w b p) (gs : Gr 1 1 0 s S) :
    Gr 1 1 0 s 1 := by
  have he : (0:ℤ) < 1 := by decide
  have f := (Gr.trace_const he 1 cen.1.1).cube he
  rw [one_pow,mul_zero] at f
  have g := f.add ((motion_one b p).lower (by decide)) he
  rw [← cen.2.2,tern_identity,add_zero] at g
  have tr := gs.cube he
  rw [mul_zero] at tr
  have diff := g.sub tr he
  rw [add_sub_cancel_left] at diff
  have m := Gr.scale_div he diff
  obtain ⟨rs,ru,rv,rw'⟩ := cen.1
  obtain ⟨U,V,W,gu,gv,gw,_,_,_⟩ := signed_regular he gs rs ru rv rw' m
  have gt := Gr.ternary he gs gu gv gw
  have fc := tr.add (((Gr.three he 1).mul gt he).lower (by decide)) he
  rw [add_zero] at fc
  have h3 := fc.unique g he
  have d := congrArg natDegree h3
  rw [natDegree_pow,natDegree_one] at d
  have r := eq_C_of_natDegree_eq_zero (show S.natDegree = 0 by omega)
  rw [gs.head he rs,map_one] at r
  rwa [r] at gs

end

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

lemma Center.cube_linear (h : Center s u v w b p) (he : 0 < e)
    (t : Gr e m 1 (gap s) L) :
    Gr e m (e+1) (3*C (s.coeff 0)^2*gap s) L := by
  have a := ((Gr.three he m).mul ((Gr.trace_const he m h.1.1).sq he) he).mul t he
  rwa [one_pow,one_mul,one_mul,mul_zero,add_zero] at a

lemma Center.cube_quadratic (h : Center s u v w b p) (he : 0 < e)
    (t : Gr e m k (gap s) L) :
    Gr e m (e+2*k) (3*C (s.coeff 0)*gap s^2) (L^2) := by
  have a := ((Gr.three he m).mul (Gr.trace_const he m h.1.1) he).mul (t.sq he) he
  rwa [one_mul,one_mul,add_zero] at a

theorem central_jet (cen : Center s u v w b p) (gs : Gr 1 1 0 s S) :
    Gr 1 1 1 (gap s) (C (p:K)*X) := by
  have he : (0:ℤ) < 1 := by decide
  have g1 := child_step cen gs
  have q := g1.sub (Gr.trace_const he 1 cen.1.1) he
  rw [sub_self] at q
  obtain ⟨H,h⟩ := q.raise he
  change Gr 1 1 1 (gap s) H at h
  have l := cen.cube_linear he h
  have t := cen.cube_quadratic he h
  have j := (((h.cube he).lower (show (2:ℤ) < 3*1 by decide)).add
    (t.lower (by decide)) he).add l he
  have d := (motion_one b p).sub j he
  rw [← cen.split,zero_add,zero_add] at d
  have eq := sub_eq_zero.mp (Gr.form_small he g1 cen.1 d)
  have z := h.initConst (gap_zero s)
  rw [← eq,coeff_add,mul_coeff_zero,coeff_X_zero,mul_zero,add_zero,coeff_C_zero] at z
  rwa [← eq,z,map_zero,zero_add] at h

lemma motion_half (b p : ℤ) : Gr 2 1 3 (motion b p) (C (p:K)*X) := by
  have he : (0:ℤ) < 2 := by decide
  have g := Gr.three he 1
  have c := (g.mul g he).mul (Gr.int he 1 b) he
  have x := (g.mul (Gr.int he 1 p) he).mul (Gr.varX he 1) he
  have t := (c.lower (show (3:ℤ) < 2+2+0 by decide)).add x he
  rw [one_mul,zero_add] at t
  exact t

theorem half_block (cen : Center s u v w b p) (h : Gr 2 1 1 (gap s) L) : False := by
  have he : (0:ℤ) < 2 := by decide
  have l := cen.cube_linear he h
  have t := cen.cube_quadratic he h
  have j := ((h.cube he).add (t.lower (by decide)) he).add l he
  have d := (motion_half b p).sub j he
  rw [← cen.split,add_zero] at d
  have hz := Gr.form_small he (cen.recover he h (by decide)) cen.1 d
  exact noLine L _ cen.2.1 (sub_eq_zero.mp hz).symm

end

/-! ## The two fractional weights -/

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

lemma twelve_dvd (g : Gr 12 7 0 l L) (z : L.coeff 0 = 0) : X^12 ∣ L := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  by_cases eq : j = 0
  · rwa [eq]
  obtain ⟨t,v,d,_,_,_,r⟩ := g j
  exact r.trans (if_neg (by omega))

lemma triple_divisor {A B C' : K[X]} (a : (X:K[X])^12 ∣ A)
    (b : (X:K[X])^12 ∣ B) (c : (X:K[X])^12 ∣ C') :
    (X:K[X])^24 ∣ (1:K[X])*(A^2+B^2+C'^2)+2*A*B*C' := by
  rw [show (24:ℕ)=12+12 by decide,pow_add,pow_two,pow_two,pow_two]
  refine dvd_add (dvd_mul_of_dvd_right (dvd_add (dvd_add (mul_dvd_mul a a)
    (mul_dvd_mul b b)) (mul_dvd_mul c c)) _) ?_
  exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_right a _) b) _

lemma motion_inner (b p : ℤ) : Gr 12 7 12 (motion b p) 0 := by
  have he : (0:ℤ) < 12 := by decide
  have g := Gr.three he 7
  have c := (g.mul g he).mul (Gr.int he 7 b) he
  have x := (g.mul (Gr.int he 7 p) he).mul (Gr.varX he 7) he
  have t := (c.lower (show (12:ℤ) < 12+12+0 by decide)).add (x.lower (by decide)) he
  rw [add_zero] at t
  exact t

theorem inner_forces_zero (cen : Center s u v w b p)
    (h : Gr 12 7 4 (gap s) L) (deg : L.natDegree ≤ 4) : L = 0 := by
  have he : (0:ℤ) < 12 := by decide
  have t := cen.cube_quadratic he h
  have l := ((Gr.three he 7).mul ((Gr.trace_const he 7 cen.1.1).sq he) he).mul h he
  have j := ((h.cube he).add (t.lower (by decide)) he).add (l.lower (by decide)) he
  have d := (motion_inner b p).sub j he
  rw [← cen.split,add_zero,add_zero,zero_sub] at d
  have z := Gr.scale_div he d
  rw [sub_self] at z
  have gs := cen.recover he h (by decide)
  obtain ⟨rs,ru,rv,rw'⟩ := cen.1
  obtain ⟨U,V,W,gu,gv,gw,zu,zv,zw⟩ :=
    signed_regular he gs rs ru rv rw' (z.lower (show (-1:ℤ)<0 by decide))
  have eq := (Gr.ternary he gs gu gv gw).unique z he
  have dvd := triple_divisor (twelve_dvd gu zu) (twelve_dvd gv zv) (twelve_dvd gw zw)
  rw [eq,dvd_neg] at dvd
  by_contra ne
  have bound := natDegree_le_of_dvd dvd (pow_ne_zero 3 ne)
  rw [natDegree_X_pow,natDegree_pow] at bound
  omega

end

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

lemma Slot.le_value {x : ℚ} {c : K} (he : 0 < e) (hz : x ≠ 0) (g : Slot e k x c) :
    k ≤ e * padicValRat 3 x := by
  by_contra! bad
  exact Slot.witness he hz rfl (g.lower bad) rfl

lemma Slot.lt_value {x : ℚ} (he : 0 < e) (hz : x ≠ 0) (g : Slot e k x 0) :
    k < e * padicValRat 3 x :=
  (g.le_value he hz).lt_of_ne (fun eq => Slot.witness he hz eq g rfl)

lemma Gr.coeff_value (he : 0 < e) (g : Gr e m k l L)
    (i : ℕ) (hi : l.coeff i ≠ 0) :
    k - m*i ≤ e * padicValRat 3 (l.coeff i) :=
  (g i).le_value he hi

lemma Gr.strict_coeff (he : 0 < e) (g : Gr e m k l L)
    (i : ℕ) (hi : l.coeff i ≠ 0) (hz : L.coeff i = 0) :
    k - m*i < e * padicValRat 3 (l.coeff i) := by
  have t := g i
  rw [hz] at t
  exact t.lt_value he hi

lemma Gr.exact_value (he : 0 < e) (g : Gr e m k l L)
    (i : ℕ) (hi : L.coeff i ≠ 0) :
    l.coeff i ≠ 0 ∧ k - m*i = e * padicValRat 3 (l.coeff i) := by
  have nz : l.coeff i ≠ 0 := by
    intro h
    have q := g i
    rw [h] at q
    exact hi q.atZero
  refine ⟨nz,(g.coeff_value he i nz).eq_or_lt.resolve_right ?_⟩
  exact fun lt => hi (Slot.unique he (g i) (Slot.strict nz lt))

lemma jet_bound (g : Gr 1 1 1 (gap s) (C (p:K)*X)) (j : ℕ)
    (hj : (gap s).coeff j ≠ 0) :
    (j=1 ∧ 0 ≤ padicValRat 3 ((gap s).coeff j)) ∨
      (2 ≤ j ∧ 2-(j:ℤ) ≤ padicValRat 3 ((gap s).coeff j)) := by
  have jp : j ≠ 0 := by rintro rfl; exact hj (gap_zero s)
  by_cases eq : j = 1
  · have a := g.coeff_value (by decide) j hj
    rw [one_mul,one_mul] at a
    omega
  have a := g.strict_coeff (by decide) j hj (by rw [coeff_C_mul,coeff_X,if_neg (Ne.symm eq),mul_zero])
  rw [one_mul,one_mul] at a
  omega

end

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

lemma local_two_impossible (cen : Center s u v w b p) (gs : Gr 1 1 0 s S)
    (low : Gr 1 0 (-2) s L) : False := by
  have hb (j : ℕ) (hj : (gap s).coeff j ≠ 0) :
      -2 ≤ padicValRat 3 ((gap s).coeff j) := by
    have jp : j ≠ 0 := by rintro rfl; exact hj (gap_zero s)
    rw [gap_high s jp] at hj ⊢
    simpa using low.coeff_value (by decide) j hj
  obtain ⟨P,inner⟩ := Gr.obtain (m:=7) (k:=4) (show (0:ℤ)<12 by decide) (gap s)
    (fun i hi => by
      have f := jet_bound (central_jet cen gs) i hi
      have d := hb i hi
      omega)
  have deg : P.natDegree ≤ 4 := by
    by_cases z : P = 0
    · simp [z]
    obtain ⟨g,eq⟩ := inner.exact_value (by decide) P.natDegree
      (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr z)
    have := hb _ g
    omega
  rw [inner_forces_zero cen inner deg] at inner
  obtain ⟨R,half⟩ := Gr.obtain (m:=1) (k:=1) (show (0:ℤ)<2 by decide) (gap s)
    (fun i hi => by
      have d := hb i hi
      have f := inner.strict_coeff (by decide) i hi (coeff_zero _)
      rw [one_mul]
      omega)
  exact half_block cen half

/-- On t+3X with trace depth at most 3, the leading polynomial is
nonzero and vanishes to order at least five at the central residue. -/
theorem local_lower_bound (cen : Center s u v w b p) (gs : Gr 1 1 0 s S)
    (low : Gr 1 0 (-3) s L) : L ≠ 0 ∧ X^5 ∣ L := by
  constructor
  · intro z
    rw [z] at low
    obtain ⟨D,g⟩ := low.raise (by decide)
    exact local_two_impossible cen gs g
  apply X_pow_dvd_iff.mpr
  intro j hj
  by_contra nz
  obtain ⟨ns,eq⟩ := low.exact_value (by decide) j nz
  have t := gs.coeff_value (by decide) j ns
  rw [zero_mul,sub_zero,one_mul] at eq
  rw [one_mul,one_mul] at t
  have jp : j ≠ 0 := by omega
  have g := jet_bound (central_jet cen gs) j (by rwa [gap_high s jp])
  rw [gap_high s jp] at g
  omega

end

/-! ## Interpolation over the integers -/

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

/-- A factor of filtration degree zero and nonzero initial form
can be cancelled even if its quotient was not known to be integral. -/
lemma Gr.factor_cancel {f g : ℚ[X]} {F G : K[X]} (hk : k ≤ 0)
    (p : Gr 1 0 k f F) (q : Gr 1 0 0 g G) (ng : G ≠ 0) (eq : f = g*l) :
    ∃ A, Gr 1 0 k l A ∧ F = G*A := by
  have he : (0:ℤ) < 1 := by decide
  obtain ⟨h,t⟩ := has_tops he 0
  obtain ⟨_,A,ha,na⟩ := t l
  have r := q.mul ha he
  rw [← eq,zero_add] at r
  rcases lt_trichotomy k (-h l) with lt | same | big
  · refine ⟨0,ha.lower lt,?_⟩
    rw [mul_zero]
    exact p.unique (r.lower lt) he
  · rw [same] at p ⊢
    exact ⟨A,ha,p.unique r he⟩
  · exact (mul_ne_zero ng (na (by omega)) (r.unique (p.lower big) he)).elim

/-- At each interpolation node, the value multiplied by the current
falling factorial is an integer. -/
def AtNodes (f : ℚ[X]) (j : ℕ) :=
  ∀ n : ℕ, ∃ a : ℤ, (n.descFactorial j:ℚ) * f.eval (n:ℚ) = (a:ℚ)

lemma AtNodes.first {f : ℚ[X]} (val : intVal f) : AtNodes f 0 := by
  intro n
  obtain ⟨a,h⟩ := val n
  exact ⟨a,by simpa using h⟩

lemma AtNodes.next {f g : ℚ[X]} {j : ℕ}
    (val : AtNodes f j) (eq : f-C (f.eval (j:ℚ)) = (X-C (j:ℚ))*g) :
    AtNodes g (j+1) := by
  intro n
  by_cases hn : n < j
  · exact ⟨0,by rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show n < j+1 by omega),
      Nat.cast_zero,zero_mul,Int.cast_zero]⟩
  obtain ⟨a,ha⟩ := val n
  obtain ⟨b,hb⟩ := val j
  rw [Nat.descFactorial_self] at hb
  refine ⟨a-(n.choose j:ℤ)*b,?_⟩
  have e := congrArg (eval (n:ℚ)) eq
  rw [eval_sub,eval_C,eval_mul,eval_sub,eval_X,eval_C] at e
  rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (not_lt.mp hn),mul_comm (_-_:ℚ),
    mul_assoc,← e,mul_sub,ha,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,← hb]
  ring

lemma AtNodes.small {f : ℚ[X]} {j : ℕ}
    (val : AtNodes f j) (lo : (padicValNat 3 j.factorial:ℤ) < -k) :
    Slot 1 k (f.eval (j:ℚ)) 0 := by
  by_cases z : f.eval (j:ℚ) = 0
  · rw [z]
    exact Slot.zero (by decide) _
  obtain ⟨a,ha⟩ := val j
  rw [Nat.descFactorial_self] at ha
  have n : (j.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have v := congrArg (padicValRat 3) ha
  rw [padicValRat.mul n z,padicValRat.of_nat,padicValRat.of_int] at v
  apply Slot.strict z
  rw [one_mul]
  omega

end

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

lemma factorial_mono {i j : ℕ} (h : i ≤ j) :
    padicValNat 3 i.factorial ≤ padicValNat 3 j.factorial :=
  (padicValNat_dvd_iff_le (Nat.factorial_ne_zero j)).mp
    (dvd_trans (pow_padicValNat_dvd (p:=3)) (Nat.factorial_dvd_factorial h))

lemma Gr.zero_in_range (k : ℤ) (j : ℕ) (f : ℚ[X]) (F : K[X])
    (gf : Gr 1 0 k f F) (integ : AtNodes f j)
    (lo : (padicValNat 3 (j+F.natDegree).factorial:ℤ) < -k) :
    F = 0 := by
  have he : (0:ℤ) < 1 := by decide
  have l : (padicValNat 3 j.factorial:ℤ) < -k :=
    lt_of_le_of_lt (by exact_mod_cast factorial_mono (Nat.le_add_right j F.natDegree)) lo
  have c := Gr.const he 0 (integ.small l)
  have y := gf.sub c he
  rw [map_zero,sub_zero] at y
  have q := (Gr.varX he 0).sub (Gr.int he 0 j) he
  rw [Int.cast_natCast,Int.cast_natCast] at q
  obtain ⟨g,eq⟩ := X_sub_C_dvd_sub_C_eval (p:=f) (a:=(j:ℚ))
  obtain ⟨G,gg,eqg⟩ := Gr.factor_cancel (by omega) y q (X_sub_C_ne_zero _) eq
  by_cases z : G = 0
  · rw [eqg,z,mul_zero]
  have nd : F.natDegree = 1+G.natDegree := by
    rw [eqg,natDegree_mul (X_sub_C_ne_zero _) z,natDegree_X_sub_C]
  have ll : (padicValNat 3 (j+1+G.natDegree).factorial:ℤ) < -k := by
    rwa [add_assoc,← nd]
  exact (z (Gr.zero_in_range k (j+1) g G gg (integ.next eq) ll)).elim
termination_by F.natDegree
decreasing_by omega

/-- Integer values force a polynomial of positive denominator depth d to
have initial degree at least the first j with v₃(j!) ≥ d. -/
theorem initial_factorial (g : Gr 1 0 k s S) (iv : intVal s) (ns : S ≠ 0) :
    -k ≤ (padicValNat 3 S.natDegree.factorial:ℤ) := by
  by_contra! hi
  exact ns (Gr.zero_in_range k 0 s S g (AtNodes.first iv) (by simpa using hi))

end

/-! ## Restriction to a residue class -/

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

lemma Gr.pow0 (h : Gr 1 0 0 l L) (n : ℕ) : Gr 1 0 0 (l^n) (L^n) := by
  have he : (0:ℤ) < 1 := by decide
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    simpa using Gr.int he 0 1
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h he

lemma Gr.compose (f : Gr 1 0 k s S) (h : Gr 1 0 0 l L) :
    Gr 1 0 k (s.comp l) (S.comp L) := by
  have he : (0:ℤ) < 1 := by decide
  let n := max s.natDegree S.natDegree + 1
  have sum1 (R : Type) [CommRing R] (p q : R[X]) (hp : p.natDegree < n) :
      p.comp q = ∑ i ∈ Finset.range n, C (p.coeff i) * q^i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' hp]
    simp only [sum_comp,C_mul_comp,X_pow_comp]
  rw [sum1 ℚ _ _ (show s.natDegree < n by unfold n; omega),
      sum1 K _ _ (show S.natDegree < n by unfold n; omega)]
  suffices ∀ A : Finset ℕ, Gr 1 0 k (∑ i ∈ A, C (s.coeff i)*l^i)
      (∑ i ∈ A, C (S.coeff i)*L^i) from this _
  intro A
  induction A using Finset.induction_on with
  | empty => simpa using Gr.zero he 0 k
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have q := f i
    rw [zero_mul,sub_zero] at q
    have prod := (Gr.const he 0 q).mul (h.pow0 i) he
    rw [add_zero] at prod
    exact prod.add ih he

lemma Gr.shift (f : Gr 1 0 k s S) (z : ℤ) :
    Gr 1 0 k (s.comp (X+C (z:ℚ))) (S.comp (X+C (z:K))) :=
  f.compose ((Gr.varX (by decide : (0:ℤ)<1) 0).add (Gr.int (by decide) 0 z) (by decide))

lemma coeff_scale (f : ℚ[X]) (i : ℕ) :
    (f.comp (3*X)).coeff i = (3:ℚ)^i * f.coeff i := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp,coeff_add,coeff_add,hp,hq,mul_add]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial,C_mul_comp,X_pow_comp,mul_pow,← mul_assoc,
      ← C_ofNat (R:=ℚ) (n:=3), ← map_pow,← map_mul,C_mul_X_pow_eq_monomial,
      C_mul_X_pow_eq_monomial,coeff_monomial,coeff_monomial]
    split
    · subst j; ring
    · ring

end

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

lemma Gr.scale_iff : Gr 1 1 k s S ↔ Gr 1 0 k (s.comp (3*X)) S := by
  constructor
  · intro g i
    have a := g i
    have b : Slot 1 (i:ℤ) ((3:ℚ)^i) 1 :=
      ⟨i,1,1,by simp,by simpa using res_ofInt 1,by simp,by simp⟩
    have q := b.mul a
    rw [one_mul,one_mul,add_sub_cancel] at q
    rw [zero_mul,sub_zero,coeff_scale]
    exact q
  · intro g i
    have a := g i
    rw [zero_mul,sub_zero,coeff_scale] at a
    have b : Slot 1 (-(i:ℤ)) ((3:ℚ)^(-(i:ℤ))) 1 :=
      ⟨-(i:ℤ),1,1,by simp,by simpa using res_ofInt 1,by simp,by simp⟩
    have q := b.mul a
    rw [one_mul,← mul_assoc,zpow_neg,zpow_natCast,inv_mul_cancel₀ (by positivity),
      one_mul,add_comm,← sub_eq_add_neg] at q
    rw [one_mul]
    exact q

lemma Gr.initial_degree (g : Gr 1 0 k s S) (t : Gr 1 1 m s L) (n : L ≠ 0) :
    k + (L.natDegree:ℤ) ≤ m := by
  obtain ⟨a,b'⟩ := t.exact_value (by decide) L.natDegree
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr n)
  have h := g.coeff_value (by decide) _ a
  simp only [zero_mul,one_mul,sub_zero] at b' h
  omega

lemma Gr.order (g : Gr 1 0 k s S) (t : Gr 1 1 m s L) {n : ℕ} (le : k+n ≤ m) :
    X^n ∣ S := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  by_contra ne
  obtain ⟨a,b'⟩ := g.exact_value (by decide) i ne
  have h := t.coeff_value (by decide) _ a
  simp only [zero_mul,one_mul,sub_zero] at b' h
  omega

lemma Gr.same_coeff (g : Gr 1 0 k s S) (t : Gr 1 1 m s L)
    (n : ℕ) (eq : k+n = m) : S.coeff n = L.coeff n := by
  have a := g n
  have b' := t n
  rw [zero_mul,sub_zero] at a
  rw [one_mul,← eq,add_sub_cancel_right] at b'
  exact Slot.unique (by decide) a b'

lemma val11 : padicValNat 3 (11:ℕ).factorial ≤ 4 := by
  by_contra! hi
  have hz := (padicValNat_dvd_iff_le (p:=3) (n:=5)
    (Nat.factorial_ne_zero 11)).mpr (by omega)
  exact (by decide : ¬ (3:ℕ)^5 ∣ (11:ℕ).factorial) hz

lemma val2 : padicValNat 3 (2:ℕ).factorial = 0 := by
  by_contra hi
  have hz := (padicValNat_dvd_iff_le (p:=3) (n:=1)
    (Nat.factorial_ne_zero 2)).mpr (by omega)
  exact (by decide : ¬ (3:ℕ)^1 ∣ (2:ℕ).factorial) hz

end

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

lemma intVal.compose {f g : ℚ[X]} (hf : intVal f) (hg : intVal g) :
    intVal (f.comp g) := by
  intro z
  obtain ⟨a,ha⟩ := hg z
  rw [eval_comp,ha]
  exact hf a

lemma intVal.triple : intVal (3*X) := by
  intro z
  exact ⟨3*z,by simp⟩

lemma intVal.shift (z : ℤ) : intVal (X+C (z:ℚ)) := by
  intro n
  exact ⟨n+z,by simp⟩

/-- The trace agrees pointwise modulo three with an integral polynomial. -/
def TraceValues (s : ℚ[X]) : Prop :=
  ∃ (q l : ℚ[X]) (L : K[X]), intVal q ∧ Gr 1 0 0 l L ∧ s-l = 3*q

lemma TraceValues.shift (tv : TraceValues s) (z : ℤ) :
    TraceValues (s.comp (X+C (z:ℚ))) := by
  obtain ⟨q,l,L,hq,gl,eq⟩ := tv
  refine ⟨_,_,_,hq.compose (intVal.shift z),gl.shift z,?_⟩
  rw [← sub_comp,eq,mul_comp,ofNat_comp]
  norm_num

lemma TraceValues.depth (tv : TraceValues s) (t : Gr 1 1 m s L)
    (neg : m < 0) (n : L ≠ 0) :
    -m+1 ≤ (padicValNat 3 L.natDegree.factorial:ℤ) := by
  obtain ⟨q,l,R,hq,gl,eq⟩ := tv
  have g : Gr 1 0 0 (3*X) 0 := by
    have a := ((Gr.three (by decide : (0:ℤ)<1) 0).mul
      (Gr.varX (by decide) 0) (by decide)).lower (show (0:ℤ)<1+0 by decide)
    exact a
  have gt := Gr.scale_iff.mpr (gl.compose g)
  have d := t.sub (gt.lower neg) (by decide)
  rw [eq,sub_zero] at d
  have y := Gr.scale_iff.mp (Gr.scale_div (by decide) d)
  have z := initial_factorial y (hq.compose intVal.triple) n
  omega

lemma TraceValues.gap (tv : TraceValues s)
    (g : Gr 1 0 k s S) (t : Gr 1 1 m s L) (n : L ≠ 0) : -3 ≤ m ∨ k + 12 ≤ m := by
  by_contra! h
  have d := tv.depth t (by omega) n
  have f := g.initial_degree t n
  have v := (factorial_mono (show L.natDegree ≤ 11 by omega)).trans val11
  omega

lemma TraceValues.child (tv : TraceValues s)
    (g : Gr 1 0 (-14) s S) : ∃ L, Gr 1 1 (-3) s L := by
  obtain ⟨h,t⟩ := has_tops (show (0:ℤ)<1 by decide) 1
  obtain ⟨_,L,q,n⟩ := t s
  rcases lt_trichotomy (-3) (-h s) with lt|same|hi
  · exact ⟨_,q.lower lt⟩
  · exact ⟨_,same.symm ▸ q⟩
  have := tv.gap g q (n (by omega))
  omega

lemma TraceValues.multiplicity (tv : TraceValues s) (g : Gr 1 0 k s S) (neg : k ≤ -15) :
    (X:K[X])^12 ∣ S := by
  obtain ⟨h,t⟩ := has_tops (show (0:ℤ)<1 by decide) 1
  obtain ⟨_,L,q,n⟩ := t s
  apply g.order q
  by_contra! hi
  have := tv.gap g q (n (by omega))
  omega

lemma child_integral (g : Gr 1 0 (-3) s S) (iv : intVal s) :
    ∃ L, Gr 1 1 0 s L := by
  obtain ⟨h,t⟩ := has_tops (show (0:ℤ)<1 by decide) 1
  obtain ⟨hn,L,q,n⟩ := t s
  by_cases z : h s = 0
  · rw [z,neg_zero] at q
    exact ⟨_,q⟩
  have nz := n (by omega)
  have d := initial_factorial (Gr.scale_iff.mp q) (iv.compose intVal.triple) nz
  have f := g.initial_degree q nz
  have v := factorial_mono (show L.natDegree ≤ 2 by omega)
  rw [val2] at v
  omega

end

/-! ## The neighbouring discs -/

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

lemma Gr.bridge (g : Gr 1 0 0 s S) : gr 0 0 s S := by
  intro i
  simp only [zero_mul,sub_zero,zpow_zero,one_mul]
  have h := g i
  rw [zero_mul,sub_zero] at h
  obtain ⟨t,x,r,le,u,eq,out⟩ := h
  rw [one_mul] at le out
  rw [eq,out]
  rcases le.eq_or_lt with l|l
  · rw [← l,zpow_zero,one_mul,if_pos rfl]
    exact u
  rw [if_neg l.ne]
  simpa only [zero_mul] using res_mul (res_power l) u

lemma eval_residue_one (gs : gr 0 0 s S)
    (sv : intVal s) (uv : intVal u) (vv : intVal v) (wv : intVal w)
    (b p z : ℤ)
    (eq : form s u v w = C ((4+9*b):ℚ) + C ((9*p):ℚ)*X) :
    S.eval (z:K) = 1 := by
  obtain ⟨a,ea⟩ := sv z
  obtain ⟨x,ex⟩ := uv z
  obtain ⟨y,ey⟩ := vv z
  obtain ⟨t,et⟩ := wv z
  have y1 := congrArg (eval (z:ℚ)) eq
  simp only [form,eval_add,eval_mul,eval_pow,eval_ofNat,eval_C,eval_X,ea,ex,ey,et] at y1
  have y2 : a^3+3*a*(x^2+y^2+t^2)+6*x*y*t = 4+9*b+9*p*z := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    exact y1
  have y3 := congrArg (Int.cast (R:=K)) y2
  push_cast at y3
  rw [show (3:K)=0 by decide,show (6:K)=0 by decide,
    show (4:K)=1 by decide,show (9:K)=0 by decide] at y3
  simp only [zero_mul,add_zero] at y3
  have y4 : ∀ r : K, r^3 = 1 → r = 1 := by decide
  have h := res_eval gs z
  rw [ea] at h
  exact (res_unique h (res_ofInt a)).trans (y4 _ y3)

lemma cubic_discrete (deg : S.natDegree ≤ 3)
    (jet : S.coeff 1 = 0)
    (f : ∀ z : ℤ, S.eval (z:K) = 1) : S.coeff 3 = 0 := by
  have a : S.eval 1 = 1 := by simpa using f 1
  have b' : S.eval (-1) = 1 := by simpa using f (-1)
  have e := S.as_sum_range_C_mul_X_pow' (show S.natDegree < 4 by omega)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at e
  have r := a.trans b'.symm
  conv_lhs at r => rw [e]
  conv_rhs at r => rw [e]
  simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X,jet,zero_mul,add_zero] at r
  apply mul_left_cancel₀ (by decide : (2:K) ≠ 0)
  rw [mul_zero]
  linear_combination r

end

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

lemma form_comp (s u v w l : ℚ[X]) :
    form (s.comp l) (u.comp l) (v.comp l) (w.comp l) = (form s u v w).comp l := by
  simp only [form,add_comp,mul_comp,pow_comp,ofNat_comp]
  norm_num

lemma four_order (g : Gr 1 0 (-3) s S)
    (sv : intVal s) (uv : intVal u) (vv : intVal v) (wv : intVal w)
    (b p : ℤ)
    (eq : form s u v w = C ((4+9*b):ℚ) + C ((3*p):ℚ)*X) :
    X^4 ∣ S := by
  obtain ⟨F,tf⟩ := child_integral g sv
  have gs := (Gr.scale_iff.mp tf).bridge
  have te : form (s.comp (3*X)) (u.comp (3*X)) (v.comp (3*X)) (w.comp (3*X)) =
      C ((4+9*b):ℚ) + C ((9*p):ℚ)*X := by
    rw [form_comp,eq,add_comp,C_comp,mul_comp,C_comp,X_comp]
    simp only [map_mul,C_ofNat]
    ring
  have q := intVal.triple
  have f (z : ℤ) := eval_residue_one gs (sv.compose q) (uv.compose q) (vv.compose q)
    (wv.compose q) b p z te
  have f0 : F.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; simpa using f 0
  have nf : F ≠ 0 := by intro z; simp [z] at f0
  have flat := trace_flat gs f0 (sv.compose q) (uv.compose q) (vv.compose q)
    (wv.compose q) b p te
  have d := g.initial_degree tf nf
  have zero := cubic_discrete (by omega) flat f
  have three := g.order tf (n:=3) (by decide)
  apply X_pow_dvd_iff.mpr
  intro j hj
  by_cases h : j = 3
  · rw [h,g.same_coeff tf 3 (by decide),zero]
  exact X_pow_dvd_iff.mp three j (by omega)

lemma three_order (g : Gr 1 0 (-3) s S) (sv : intVal s) :
    X^3 ∣ S := by
  obtain ⟨_,t⟩ := child_integral g sv
  exact g.order t (by decide)

lemma good_neighbor (g : Gr 1 0 (-3) s S)
    (sv : intVal s) (uv : intVal u) (vv : intVal v) (wv : intVal w)
    (b p a : ℤ) (ha : (p:K)*(a:K) = 1)
    (eq : form s u v w = C ((1+9*b):ℚ) + C ((3*p):ℚ)*X) :
    X^4 ∣ S.comp (X+C (a:K)) := by
  obtain ⟨k,hk⟩ := cast_dvd_three (z:=p*a-1) (by rw [Int.cast_sub,Int.cast_mul,ha,Int.cast_one,sub_self])
  have kh := congrArg (Int.cast (R:=ℚ)) hk
  push_cast at kh
  apply four_order (g.shift a) (sv.compose (intVal.shift a)) (uv.compose (intVal.shift a))
    (vv.compose (intVal.shift a)) (wv.compose (intVal.shift a)) (b+k) p
  rw [form_comp,eq,add_comp,C_comp,mul_comp,C_comp,X_comp]
  rw [Int.cast_add,mul_add,← map_mul]
  rw [show (3 * (p:ℚ)) * a = 3 + 9*k by linear_combination 3*kh]
  simp only [map_add,map_mul,map_one,C_ofNat]
  ring

end

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

lemma restore_shift {n : ℕ} {c : K}
    (dv : X^n ∣ S.comp (X+C c)) : (X-C c)^n ∣ S := by
  obtain ⟨a,h⟩ := dv
  have r := congrArg (fun x : K[X] => x.comp (X-C c)) h
  rw [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X,mul_comp,X_pow_comp] at r
  exact ⟨_,r⟩

lemma linear_coprime {x y : K} (xy : x ≠ y) : IsCoprime (X-C x) (X-C y) :=
  isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr xy).isUnit

lemma three_roots (ns : S ≠ 0) {i j k : ℕ} {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (diff : x ≠ y)
    (a : X^i ∣ S) (b : X^j ∣ S.comp (X+C x)) (c : X^k ∣ S.comp (X+C y)) :
    i+j+k ≤ S.natDegree := by
  have cp (z : K) (hz : z ≠ 0) : IsCoprime X (X-C z) := by
    simpa using linear_coprime (Ne.symm hz)
  have d := restore_shift b
  have f := restore_shift c
  have ab := (cp x hx).pow.mul_dvd a d
  have abc := ((cp y hy).pow.mul_left (linear_coprime diff).pow).mul_dvd ab f
  have le := natDegree_le_of_dvd abc ns
  have na : (X:K[X])^i ≠ 0 := pow_ne_zero _ X_ne_zero
  have nb := pow_ne_zero j (X_sub_C_ne_zero x)
  have nc := pow_ne_zero k (X_sub_C_ne_zero y)
  rwa [natDegree_mul (mul_ne_zero na nb) nc,natDegree_mul na nb,
    natDegree_X_pow,natDegree_pow,natDegree_pow,natDegree_X_sub_C,
    natDegree_X_sub_C,mul_one,mul_one] at le

lemma unit_mod (p : ℤ) (hp : (p:K) ≠ 0) :
    (p:K)*(p:K) = 1 ∧ ((-p:ℤ):K) ≠ 0 ∧ (p:K) ≠ ((-p:ℤ):K) := by
  rw [Int.cast_neg]
  exact (by decide : ∀ c : K, c ≠ 0 → c*c=1 ∧ -c ≠ 0 ∧ c ≠ -c) _ hp

lemma twelve_local (cen : Center s u v w b p)
    (sv : intVal s) (uv : intVal u) (vv : intVal v) (wv : intVal w)
    (z : ℤ) (eq : form s u v w = C ((1+9*z):ℚ) + C ((3*p):ℚ)*X)
    (g : Gr 1 0 (-3) s S) : 12 ≤ S.natDegree := by
  obtain ⟨D,t⟩ := child_integral g sv
  obtain ⟨ne,d⟩ := local_lower_bound cen t g
  obtain ⟨a,y,xy⟩ := unit_mod _ cen.2.1
  have e := good_neighbor g sv uv vv wv z p p a eq
  have f := three_order (g.shift (-p)) (sv.compose (intVal.shift _))
  exact three_roots ne cen.2.1 y xy d e f

lemma large_degree (ns : S ≠ 0) (tv : TraceValues s)
    (g : Gr 1 0 k s S) (neg : k ≤ -15) : 36 ≤ S.natDegree := by
  obtain ⟨_,ny,xy⟩ := unit_mod 1 (by decide)
  exact three_roots ns (by decide : ((1:ℤ):K) ≠ 0) ny xy (tv.multiplicity g neg)
    ((tv.shift 1).multiplicity (g.shift 1) neg)
    ((tv.shift (-1)).multiplicity (g.shift (-1)) neg)

end

/-! ## Application to a polynomial identity with linear right side -/

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

theorem offset (b c : ℤ) (hb : ¬ (3:ℤ) ∣ b) :
    ∃ t : ℤ, (b*t+c)%9 = 1 := by
  have hu : b^6 % 9 = 1 := by
    have eq : b^6 % 9 = (b%9)^6 % 9 := ((Int.mod_modEq b 9).pow 6).symm
    rw [eq]
    have l := Int.emod_nonneg b (by decide : (9:ℤ) ≠ 0)
    have h := Int.emod_lt_of_pos b (by decide : (0:ℤ) < 9)
    have h0 : b%9 ≠ 0 := by omega
    have h3 : b%9 ≠ 3 := by omega
    have h6 : b%9 ≠ 6 := by omega
    interval_cases b % 9 <;> first | decide | contradiction
  refine ⟨b^5*(1-c),?_⟩
  rw [show b*(b^5*(1-c))+c = b^6*(1-c)+c by ring, Int.add_emod,
    Int.mul_emod,hu]
  omega

lemma trace_congruent (y x z t T : ℤ)
    (eq : y^3+3*y*(x^2+z^2+t^2)+6*x*z*t = T) : (y:K) = (T:K) := by
  have g := congrArg (Int.cast (R:=K)) eq
  push_cast at g
  rw [show (3:K)=0 by decide,show (6:K)=0 by decide] at g
  simp only [zero_mul,add_zero] at g
  exact ((by decide : ∀ u : K, u^3=u) _).symm.trans g

lemma unit_data (y x z t b : ℤ)
    (eq : y^3+3*y*(x^2+z^2+t^2)+6*x*z*t = 1+9*b) :
    (y:K) = 1 ∧ (x:K)=0 ∧ (z:K)=0 ∧ (t:K)=0 ∧ ∃ a : ℤ, y^3=1+9*a := by
  have g := trace_congruent _ _ _ _ _ eq
  rw [Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_ofNat,
    show (9:K)=0 by decide,zero_mul,add_zero] at g
  obtain ⟨j,hj⟩ := cast_dvd_three (z:=y-1) (by rw [Int.cast_sub,Int.cast_one,g,sub_self])
  let a := j+3*j^2+3*j^3
  have hi : y^3 = 1+9*a := by
    rw [show y=1+3*j by omega]
    dsimp [a]
    ring
  have h : y*(x^2+z^2+t^2)+2*x*z*t = 3*(b-a) := by
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    linear_combination eq - hi
  have q := congrArg (Int.cast (R:=K)) h
  push_cast at q
  rw [g,one_mul,show (3:K)=0 by decide,zero_mul] at q
  have small : ∀ r s t : K, r^2+s^2+t^2+2*r*s*t=0 → r=0 ∧ s=0 ∧ t=0 := by decide
  obtain ⟨rx,rz,rt⟩ := small _ _ _ q
  exact ⟨g,rx,rz,rt,a,hi⟩

lemma form_eval_int {n : ℚ} {y x z t T : ℤ}
    (ey : s.eval n = (y:ℚ)) (ex : u.eval n = (x:ℚ)) (ez : v.eval n = (z:ℚ))
    (et : w.eval n = (t:ℚ)) (eq : (form s u v w).eval n = (T:ℚ)) :
    y^3+3*y*(x^2+z^2+t^2)+6*x*z*t = T := by
  simp only [form,eval_add,eval_mul,eval_ofNat,eval_pow,ey,ex,ez,et] at eq
  apply Int.cast_injective (α:=ℚ)
  push_cast
  exact eq

end

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

lemma trace_values (sv : intVal s) (uv : intVal u) (vv : intVal v) (wv : intVal w)
    (p q : ℤ) (eq : form s u v w = C (p:ℚ)*X+C (q:ℚ)) : TraceValues s := by
  have he : (0:ℤ) < 1 := by decide
  let A := C (p:ℚ)*X+C (q:ℚ)
  refine ⟨C (1/3:ℚ)*(s-A),A,_,?_,((Gr.int he 0 p).mul (Gr.varX he 0) he).add
    (Gr.int he 0 q) he,?_⟩
  · intro n
    obtain ⟨y,ey⟩ := sv n
    obtain ⟨x,ex⟩ := uv n
    obtain ⟨z,ez⟩ := vv n
    obtain ⟨t,et⟩ := wv n
    have e : A.eval (n:ℚ) = ((p*n+q:ℤ):ℚ) := by simp [A]
    have h := form_eval_int ey ex ez et (T:=p*n+q) (by rw [eq]; exact e)
    have a := trace_congruent _ _ _ _ _ h
    obtain ⟨r,hr⟩ := cast_dvd_three (z:=y-(p*n+q)) (by rw [Int.cast_sub,a,sub_self])
    refine ⟨r,?_⟩
    rw [eval_mul,eval_C,eval_sub,ey,e]
    have d := congrArg (Int.cast (R:=ℚ)) hr
    rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at d
    linear_combination d/3
  · rw [← mul_assoc,← C_ofNat (R:=ℚ) (n:=3),← map_mul,
      show (3:ℚ)*(1/3) = 1 by norm_num,map_one,one_mul]

lemma prepare_center (sv : intVal s) (uv : intVal u) (vv : intVal v) (wv : intVal w)
    (p q : ℤ) (hp : (p:K) ≠ 0) (eq : form s u v w = C ((1+9*q):ℚ)+C ((3*p):ℚ)*X) :
    ∃ b, Center s u v w b p := by
  obtain ⟨y,ey⟩ := sv 0
  obtain ⟨x,ex⟩ := uv 0
  obtain ⟨z,ez⟩ := vv 0
  obtain ⟨t,et⟩ := wv 0
  rw [Int.cast_zero] at ey ex ez et
  have h := form_eval_int ey ex ez et (T:=1+9*q) (by simp [eq])
  obtain ⟨ry,rx,rz,rt,a,ha⟩ := unit_data _ _ _ _ q h
  simp only [← coeff_zero_eq_eval_zero] at ey ex ez et
  refine ⟨q-a,⟨?_,?_,?_,?_⟩,hp,?_⟩
  · rw [ey,← ry]; exact res_ofInt _
  · rw [ex,← rx]; exact res_ofInt _
  · rw [ez,← rz]; exact res_ofInt _
  · rw [et,← rt]; exact res_ofInt _
  have acast := congrArg (Int.cast (R:=ℚ)) ha
  push_cast at acast
  rw [eq,ey,← map_pow,acast]
  unfold motion
  rw [Int.cast_sub]
  simp only [map_add,map_mul,map_one,C_ofNat,map_sub]
  ring

end

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

theorem trace_depth (sv : intVal s) (uv : intVal u) (vv : intVal v) (wv : intVal w)
    (p q : ℤ) (hp : ¬ (3:ℤ) ∣ p) (eq : form s u v w = C (p:ℚ)*X+C (q:ℚ))
    (g : Gr 1 0 (-14) s S) : False := by
  have h0 : (p:K) ≠ 0 := fun e => hp (cast_dvd_three e)
  obtain ⟨t,ht⟩ := offset p q hp
  let B := (p*t+q)/9
  have ht' : p*t+q = 1+9*B := by
    dsimp only [B]
    omega
  let l : ℚ[X] := (X+C (t:ℚ)).comp (3*X)
  have gl := (trace_values sv uv vv wv p q eq).shift t
  have shifted := g.shift t
  obtain ⟨F,ff⟩ := gl.child shifted
  have gf := Gr.scale_iff.mp ff
  have cap := shifted.initial_degree ff
  rw [comp_assoc] at gf
  have ev : form (s.comp l) (u.comp l) (v.comp l) (w.comp l) =
      C ((1+9*B):ℚ)+C ((3*p):ℚ)*X := by
    have h := congrArg (Int.cast (R:=ℚ)) ht'
    push_cast at h
    rw [form_comp,eq,add_comp,mul_comp,C_comp,X_comp,C_comp,← h]
    dsimp only [l]
    rw [add_comp,X_comp,C_comp]
    simp only [map_mul,map_add,C_ofNat]
    ring
  have iv : intVal l := (intVal.shift t).compose intVal.triple
  obtain ⟨a,cen⟩ := prepare_center (sv.compose iv) (uv.compose iv) (vv.compose iv)
    (wv.compose iv) p B h0 ev
  have ge := twelve_local cen (sv.compose iv) (uv.compose iv) (vv.compose iv)
    (wv.compose iv) B ev gf
  have ne : F ≠ 0 := by intro z; simp [z] at ge
  have := cap ne
  omega

/-- If the cubic form is affine with slope prime to 3, a coefficient at
index ≥36 realizes the maximum denominator depth, which is ≥15. -/
theorem trace_extreme (sv : intVal s) (uv : intVal u) (vv : intVal v) (wv : intVal w)
    (p q : ℤ) (hp : ¬ (3:ℤ) ∣ p) (eq : form s u v w = C (p:ℚ)*X+C (q:ℚ)) :
    ∃ i : ℕ, 36 ≤ i ∧ (3:ℕ)^15 ∣ (s.coeff i).den ∧
      ∀ j : ℕ, padicValRat 3 (s.coeff i) ≤ padicValRat 3 (s.coeff j) := by
  obtain ⟨h,t⟩ := has_tops (show (0:ℤ)<1 by decide) 0
  obtain ⟨_,S,g,n⟩ := t s
  have neg : -h s ≤ -15 := by
    by_contra! low
    rcases lt_or_eq_of_le (show -14 ≤ -h s by omega) with lt|same
    · exact trace_depth sv uv vv wv p q hp eq (g.lower lt)
    rw [← same] at g
    exact trace_depth sv uv vv wv p q hp eq g
  have ns := n (by omega)
  have d := large_degree ns (trace_values sv uv vv wv p q eq) g neg
  obtain ⟨_,e⟩ := g.exact_value (by decide) S.natDegree
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr ns)
  simp only [zero_mul,sub_zero,one_mul] at e
  refine ⟨S.natDegree,d,?_,?_⟩
  · rw [padicValRat_def] at e
    exact (padicValNat_dvd_iff_le (s.coeff S.natDegree).den_ne_zero).mpr (by omega)
  intro j
  rw [← e]
  by_cases hz : s.coeff j = 0
  · rw [hz,padicValRat.zero]
    omega
  simpa using g.coeff_value (by decide) j hz

end

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}
  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

lemma intVal.add {f g : ℚ[X]} (h : intVal f) (q : intVal g) : intVal (f+g) := by
  intro z
  obtain ⟨r,er⟩ := h z
  obtain ⟨t,et⟩ := q z
  exact ⟨r+t,by rw [eval_add,er,et,Int.cast_add]⟩

lemma intVal.sub {f g : ℚ[X]} (h : intVal f) (q : intVal g) : intVal (f-g) := by
  intro z
  obtain ⟨r,er⟩ := h z
  obtain ⟨t,et⟩ := q z
  exact ⟨r-t,by rw [eval_sub,er,et,Int.cast_sub]⟩

lemma hadamard (a b c d : ℚ[X]) : form (a+b+c+d)
    (a+b-c-d) (a-b+c-d) (a-b-c+d) = 16*(a^3+b^3+c^3+d^3) := by
  unfold form
  ring

theorem four_cubes_trace (α : Fin 4 → ℚ[X]) (P Q : ℤ)
    (iv : ∀ i : Fin 4, ∀ z : ℤ, ∃ v : ℤ, (α i).eval (z:ℚ) = (v:ℚ))
    (eq : ∑ i : Fin 4, (α i)^3 = C (P:ℚ) * X + C (Q:ℚ)) (hp : ¬ (3:ℤ) ∣ P) :
    let s := α 0 + α 1 + α 2 + α 3
    ∃ i : ℕ, 36 ≤ i ∧ (3:ℕ)^15 ∣ (s.coeff i).den ∧
      ∀ j : ℕ, padicValRat 3 (s.coeff i) ≤ padicValRat 3 (s.coeff j) := by
  have a : intVal (α 0) := iv 0
  have b : intVal (α 1) := iv 1
  have c : intVal (α 2) := iv 2
  have d : intVal (α 3) := iv 3
  have np : ¬ (3:ℤ) ∣ 16*P := by
    intro e
    exact hp ((Int.prime_three.dvd_mul.mp e).resolve_left (by decide))
  apply trace_extreme (((a.add b).add c).add d) (((a.add b).sub c).sub d)
    (((a.sub b).add c).sub d) (((a.sub b).sub c).add d) (16*P) (16*Q) np
  rw [Fin.sum_univ_four] at eq
  rw [hadamard,eq]
  push_cast
  simp only [map_mul,C_ofNat]
  ring

end

end FourCubesTrace

theorem OMA.solution : OMA.R_mo_446494_R1_H2_R1.H1 := by
  intro α P Q iv eq hp
  obtain ⟨i,hi,dv,_⟩ := FourCubesTrace.four_cubes_trace α P Q iv eq hp
  exact ⟨i,by omega,dvd_trans (pow_dvd_pow 3 (show 14 ≤ 15 by decide)) dv⟩
