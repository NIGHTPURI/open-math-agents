import OMAReductions.R_mo_446494_R1_H2_R1
import Mathlib

/-!
# A large denominator in a signed sum of four integer-valued polynomials

Step mo-446494.R1.H2.R1.H2, the signed bound in the merged reduction #283317.
Credit: @NIGHTPURI.

The mathematical argument is based on TheBeems's proof in #283317, Sections 1–8,
including the work on Markoff descent and slopes credited there (see also
PR #279766). Some filtration, descent and interpolation lemmas are shared
with my trace proof #334528. This file checks independently of that PR.

* `Gr e m k` records the initial polynomial over the field with three
  elements at weight k, giving 3 weight e and X weight m. The trace and
  the signed coordinates are undivided. The cubic form is 16 times the
  right side of the original identity.
* `at_most_five` excludes local depth six by a single weight 4/5, using
  the central expansion. `first_grid` and `second_grid` use fixed rational
  weights in place of choosing a maximizer over all coefficient slopes.
* `Duo` records two successive layers. `no_nine` excludes the 5/9 case
  by comparing coefficients up to index six in a second filtration.
* At 2/3, `Normal.eighth` determines two combinations of coefficients.
  `LocalCase.partner` forces proportionality by looking at the two
  neighboring residue classes, using `quintic_test` on the 7 mod 9 disc.
  `Normal.tangents` gives the initial forms at 1/2.
* `Ext` adjoins a symbol rho with square 3. Evaluating at
  rho times (1 + rho times z) for the three residues of z yields the
  contradiction in `Normal.impossible`.
* `Affine.high` treats arbitrary integer-valued coordinates. With global
  depth exactly 23 the three root orders are at least 18, 18 and 17.
  With larger depth all three are at least 18. `signed_extreme` returns
  a coefficient of minimal valuation in the chosen signed sum.

The square obstruction H3 and the original MathOverflow question remain open.
-/

namespace SignedFourCubes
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

lemma res_sum {α : Type} (A : Finset α) (u : α → ℚ) (v : α → K)
    (H : ∀ i ∈ A, residue (u i) (v i)) :
    residue (∑ i ∈ A, u i) (∑ i ∈ A, v i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using res_zero
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact res_add (H i (by simp)) (ih (fun j hj => H j (by simp [hj])))

lemma gr_pair {U V : K[X]} (hu : U ≠ 0) : U^2 + V^2 ≠ 0 := by
  intro eq
  have e := congrArg leadingCoeff (eq_neg_of_add_eq_zero_left eq)
  rw [leadingCoeff_pow,leadingCoeff_neg,leadingCoeff_pow] at e
  have h : ∀ u v : K, u^2 = -(v^2) → u = 0 := by decide
  exact hu (leadingCoeff_eq_zero.mp (h _ _ e))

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

noncomputable def form (s u v w : ℚ[X]) := s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w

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

lemma cast_dvd_three {z : ℤ} (h : (z:K) = 0) : (3:ℤ) ∣ z := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp h

lemma gr_two : (2:K[X]) ≠ 0 := by
  rw [← C_ofNat (R:=K) (n:=2)]
  exact C_ne_zero.mpr (by decide)

/-! ## Coefficient filtrations for fractional weights -/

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

/-! ## Polynomial Vieta moves at the central residue -/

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

/-! ## Descent for the zero Markoff equation -/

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

/-! ## The central expansion of the trace -/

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

/-! ## Newton interpolation at integer arguments -/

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

/-! ## Restriction to residue classes -/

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

end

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

end

section
variable {e m k : ℤ} {h : ℚ[X] → ℤ}
  {s u v w : ℚ[X]} {S U V W : K[X]}

  {a b p : ℤ} {l : ℚ[X]} {L : K[X]}

lemma form_comp (s u v w l : ℚ[X]) :
    form (s.comp l) (u.comp l) (v.comp l) (w.comp l) = (form s u v w).comp l := by
  simp only [form,add_comp,mul_comp,pow_comp,ofNat_comp]
  norm_num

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

end

/-! ## Undivided Hadamard coordinates -/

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

end

/-! ## Bounds and restriction at small depths -/

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

def Low (e m k : ℤ) (s : ℚ[X]) := ∃ S, Gr e m k s S

lemma Low.mono (g : Low e m k s) (le : j ≤ k) : Low e m j s := by
  obtain ⟨F,g⟩ := g
  rcases le.eq_or_lt with rfl|lt
  · exact ⟨_,g⟩
  exact ⟨_,g.lower lt⟩

lemma Low.shift (g : Low 1 0 k s) (z : ℤ) : Low 1 0 k (s.comp (X+C (z:ℚ))) := by
  obtain ⟨F,g⟩ := g
  exact ⟨_,g.shift z⟩

lemma Low.coeff (g : Low 1 0 k s) (i : ℕ) (hi : s.coeff i ≠ 0) :
    k ≤ padicValRat 3 (s.coeff i) := by
  obtain ⟨F,g⟩ := g
  simpa using g.coeff_value (by decide) _ hi

lemma Low.gap (g : Low 1 0 k s) (i : ℕ) (hi : (gap s).coeff i ≠ 0) :
    k ≤ padicValRat 3 ((gap s).coeff i) := by
  have jp : i ≠ 0 := by rintro rfl; exact hi (gap_zero s)
  rw [gap_high s jp] at hi ⊢
  exact g.coeff _ hi

lemma Low.scale (g : Low 1 1 k s) : Low 1 0 k (s.comp (3*X)) := by
  obtain ⟨F,g⟩ := g
  exact ⟨_,Gr.scale_iff.mp g⟩

lemma intVal.gap (iv : intVal s) (g : Gr 1 0 k s S)
    (t : Gr 1 1 m s L) (n : L ≠ 0) (i d : ℕ)
    (h : padicValNat 3 i.factorial ≤ d) : -(d:ℤ) ≤ m ∨ k+i < m := by
  by_contra! hn
  have v := initial_factorial (Gr.scale_iff.mp t) (iv.compose intVal.triple) n
  have f := g.initial_degree t n
  have r := (factorial_mono (show L.natDegree ≤ i by omega)).trans h
  omega

lemma intVal.restrict (iv : intVal s) (g : Low 1 0 k s) (i d : ℕ)
    (h : padicValNat 3 i.factorial ≤ d) (le : -(d:ℤ) ≤ k+i+1) :
    Low 1 1 (-d) s := by
  obtain ⟨h',t⟩ := has_tops (by decide : (0:ℤ)<1) 1
  obtain ⟨_,F,q,n⟩ := t s
  obtain ⟨A,f⟩ := g
  refine Low.mono ⟨_,q⟩ ?_
  by_contra! hn
  have := iv.gap f q (n (by omega)) i d h
  omega

lemma intVal.order (iv : intVal s) (g : Gr 1 0 k s S) (i d : ℕ)
    (h : padicValNat 3 i.factorial ≤ d) (le : k + i + 1 ≤ -(d:ℤ)) :
    X^(i+1) ∣ S := by
  obtain ⟨h',t⟩ := has_tops (by decide : (0:ℤ)<1) 1
  obtain ⟨_,F,q,n⟩ := t s
  apply g.order q
  by_contra! hn
  have := iv.gap g q (n (by omega)) i d h
  omega

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

lemma trace_low (f : Low 1 m 0 (form s u v w)) (hk : k < 0)
    (hu : Low 1 m k u) (hv : Low 1 m k v) (hw : Low 1 m k w) :
    Low 1 m (k+1) s := by
  have he : (0:ℤ)<1 := by decide
  obtain ⟨h,t⟩ := has_tops he m
  obtain ⟨_,S,gs,ns⟩ := t s
  refine Low.mono ⟨_,gs⟩ ?_
  by_contra! hn
  obtain ⟨U,gu⟩ := hu.mono (show -h s ≤ k by omega)
  obtain ⟨V,gv⟩ := hv.mono (show -h s ≤ k by omega)
  obtain ⟨W,gw⟩ := hw.mono (show -h s ≤ k by omega)
  obtain ⟨A,ga⟩ := f
  have sum := ((gu.sq he).add (gv.sq he) he).add (gw.sq he) he
  have g := (gs.mul sum he).lower (show 3*(-h s)-1 < -h s + 2*(-h s) by omega)
  have d := (Gr.triple he gu gv gw).lower (show 3*(-h s)-1 < -h s + -h s + -h s by omega)
  have r := (Gr.three he m).mul (g.add d he) he
  rw [show 1+(3*(-h s)-1) = 3*(-h s) by omega, add_zero, mul_zero] at r
  have z := (gs.cube he).add r he
  rw [add_zero,← tern,← tern_identity] at z
  exact (pow_ne_zero 3 (ns (by omega))) (z.unique (ga.lower (by omega)) he)

lemma Center.base (cen : Center s u v w b p) (m : ℤ) (hm : 0 ≤ m) :
    Low 1 m 0 (form s u v w) := by
  have he : (0:ℤ)<1 := by decide
  have g := Gr.three he m
  have c := (g.mul g he).mul (Gr.int he m b) he
  have x := (g.mul (Gr.int he m p) he).mul (Gr.varX he m) he
  rw [cen.2.2]
  have f := (Gr.trace_const he m cen.1.1).cube he
  rw [mul_zero] at f
  exact ⟨_,f.add ((c.lower (by decide : (0:ℤ) < 1+1+0)).add (x.lower (by omega)) he) he⟩

lemma fact4 : padicValNat 3 (4:ℕ).factorial ≤ 1 := by
  by_contra! h
  have hz := (padicValNat_dvd_iff_le (p:=3) (n:=2) (Nat.factorial_ne_zero 4)).mpr h
  exact (by decide : ¬ (3:ℕ)^2 ∣ (4:ℕ).factorial) hz

lemma fact16 : padicValNat 3 (16:ℕ).factorial ≤ 6 := by
  by_contra! h
  have hz := (padicValNat_dvd_iff_le (p:=3) (n:=7) (Nat.factorial_ne_zero 16)).mpr h
  exact (by decide : ¬ (3:ℕ)^7 ∣ (16:ℕ).factorial) hz

lemma Center.no_child_pole (cen : Center s u v w b p)
    (iu : intVal u) (iv : intVal v) (iw : intVal w)
    (hu : Low 1 0 (-6) u) (hv : Low 1 0 (-6) v) (hw : Low 1 0 (-6) w) :
    Low 1 1 0 s := by
  exact trace_low (cen.base 1 (by decide)) (show -(1:ℤ)<0 by decide)
    (iu.restrict hu 4 1 fact4 (by decide)) (iv.restrict hv 4 1 fact4 (by decide))
    (iw.restrict hw 4 1 fact4 (by decide))

end

/-! ## Fixed rational weights and the depth-six obstruction -/

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

lemma Center.contact (cen : Center s u v w b p) (he : 0 < e) (hm : 0 < m)
    (eq : 3*k = e) (h : Gr e m k (gap s) L) :
    ∃ U V W, Gr e m 0 u U ∧ Gr e m 0 v V ∧ Gr e m 0 w W ∧
      U.coeff 0 = 0 ∧ V.coeff 0 = 0 ∧ W.coeff 0 = 0 ∧
      1*(U^2+V^2+W^2)+2*U*V*W = -(L^3) := by
  have q := Gr.three he m
  have c := (q.mul q he).mul (Gr.int he m b) he
  have x := (q.mul (Gr.int he m p) he).mul (Gr.varX he m) he
  have r : Gr e m e (motion b p) 0 := by
    have a := (c.lower (show e < e+e+0 by omega)).add (x.lower (by omega)) he
    rwa [add_zero] at a
  have t := cen.cube_quadratic he h
  have lin := (q.mul ((Gr.trace_const he m cen.1.1).sq he) he).mul h he
  have u3 := h.cube he
  rw [eq] at u3
  have co := (u3.add (t.lower (by omega)) he).add (lin.lower (by omega)) he
  have d := r.sub co he
  rw [← cen.split,add_zero,add_zero,zero_sub] at d
  have z := Gr.scale_div he d
  rw [sub_self] at z
  have gs := cen.recover he h (by omega)
  obtain ⟨rs,ru,rv,rw'⟩ := cen.1
  obtain ⟨U,V,W,gu,gv,gw,zu,zv,zw⟩ :=
    signed_regular he gs rs ru rv rw' (z.lower (show (-1:ℤ)<0 by decide))
  exact ⟨U,V,W,gu,gv,gw,zu,zv,zw,(Gr.ternary he gs gu gv gw).unique z he⟩

lemma Gr.central_order (g : Gr e m 0 s S) (he : 0 < e)
    {d : ℕ} (bound : ∀ i : ℕ, 0 < i → i < d → ∀ a : ℤ, -(m*i) ≠ e*a)
    (z : S.coeff 0 = 0) : X^d ∣ S := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  by_cases jz : j = 0
  · rwa [jz]
  by_contra ne
  obtain ⟨a,b⟩ := g.exact_value he j ne
  rw [zero_sub] at b
  exact bound j (by omega) hj _ b

lemma Center.no_contact (cen : Center s u v w b p) (he : 0 < e) (hm : 0 < m)
    (eq : 3*k = e) (h : Gr e m k (gap s) L)
    (d : ℕ) (bound : ∀ i : ℕ, 0 < i → i < d → ∀ a : ℤ, -(m*i) ≠ e*a)
    (deg : 3*L.natDegree < d+d) : L = 0 := by
  obtain ⟨U,V,W,gu,gv,gw,zu,zv,zw,rel⟩ := cen.contact he hm eq h
  have a := gu.central_order he bound zu
  have b' := gv.central_order he bound zv
  have c := gw.central_order he bound zw
  have q : (X:K[X])^(d+d) ∣ L^3 := by
    rw [← dvd_neg,← rel,pow_add,pow_two,pow_two,pow_two]
    refine dvd_add (dvd_mul_of_dvd_right (dvd_add (dvd_add (mul_dvd_mul a a)
      (mul_dvd_mul b' b')) (mul_dvd_mul c c)) _) ?_
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_right a _) b') _
  by_contra ne
  have r := natDegree_le_of_dvd q (pow_ne_zero 3 ne)
  rw [natDegree_X_pow,natDegree_pow] at r
  omega

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

def Window (d : ℕ) (s : ℚ[X]) : Prop :=
  intVal s ∧ ∃ l, Low 1 0 (-d) l ∧ s = l.comp (3*X)

lemma Window.child {d : ℕ} (w : Window d s) (hd : d ≤ 23) : Low 1 0 (-6) s := by
  have iv := w.1
  obtain ⟨_,l,⟨L,g⟩,rfl⟩ := w
  obtain ⟨h,t⟩ := has_tops (by decide : (0:ℤ)<1) 1
  obtain ⟨_,F,q,n⟩ := t l
  refine Low.mono ⟨_,Gr.scale_iff.mp q⟩ ?_
  by_contra! hn
  have z := n (by omega)
  have v := initial_factorial (Gr.scale_iff.mp q) iv z
  have b' := g.initial_degree q z
  have r := (factorial_mono (show F.natDegree ≤ 16 by omega)).trans fact16
  omega

lemma Window.degree {d : ℕ} (g : Window d s) (gs : Gr 1 0 k s S)
    (ne : S ≠ 0) : (S.natDegree:ℤ) ≤ d+k := by
  obtain ⟨_,l,⟨L,q⟩,rfl⟩ := g
  have a := q.initial_degree (Gr.scale_iff.mpr gs) ne
  omega

lemma Window.drop_six {d : ℕ} (g : Window d s) (hd : d ≤ 23)
    (h : Gr 15 12 0 s S) : Low 1 0 (-5) s := by
  have iv := g.1
  obtain ⟨L,q⟩ := g.child hd
  suffices L = 0 by rw [this] at q; exact q.raise (by decide)
  by_contra ne
  have a : X^8 ∣ L := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    by_contra n
    obtain ⟨r,y⟩ := q.exact_value (by decide) i n
    have v := h.coeff_value (by decide) _ r
    omega
  obtain ⟨_,ny,xy⟩ := unit_mod 1 (by decide)
  have m (z : ℤ) :=
    (iv.compose (intVal.shift z)).order (q.shift z) 4 1 fact4 (by decide)
  have le := three_roots ne (by decide : ((1:ℤ):K) ≠ 0) ny xy a (m 1) (m (-1))
  have deg := g.degree q ne
  omega

theorem at_most_five {d : ℕ} (hd : d ≤ 23)
    (cen : Center s u v w b p) (wu : Window d u) (wv : Window d v) (ww : Window d w) :
    Low 1 0 (-5) u ∧ Low 1 0 (-5) v ∧ Low 1 0 (-5) w := by
  have hu := wu.child hd
  have hv := wv.child hd
  have hw := ww.child hd
  obtain ⟨S,gs⟩ := cen.no_child_pole wu.1 wv.1 ww.1 hu hv hw
  have jet := central_jet cen gs
  have tr := trace_low (cen.base 0 (by decide)) (by decide : (-6:ℤ)<0) hu hv hw
  obtain ⟨L,h⟩ := Gr.obtain (m:=12) (k:=5) (show (0:ℤ)<15 by decide) (gap s)
    (fun i hi => by
      have f := jet_bound jet i hi
      have r := tr.gap i hi
      omega)
  obtain ⟨_,_,_,gu,gv,gw,_⟩ := cen.contact (by decide) (by decide) (by decide) h
  exact ⟨wu.drop_six hd gu,wv.drop_six hd gv,ww.drop_six hd gw⟩

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

def Jet (s : ℚ[X]) (p : ℤ) :=
  Gr 1 1 1 (gap s) (C (p:K)*X) ∧ Low 1 0 (-4) s

lemma first_grid (cen : Center s u v w b p) (h : Jet s p) :
    ∃ L, Gr 3 2 1 (gap s) L ∧ L = C (L.coeff 5) * X^5 := by
  obtain ⟨A,t⟩ := Gr.obtain (m:=13) (k:=6) (by decide : (0:ℤ)<18) (gap s)
    (fun i hi => by
      have f := jet_bound h.1 i hi
      have d := h.2.gap i hi
      by_cases H : 9 ≤ i
      · omega
      have I : i ≤ 8 := by omega
      interval_cases i <;> omega)
  have z : A=0 := by
    apply cen.no_contact (by decide) (by decide) (by decide) t 18
    · intros; omega
    by_contra! le
    have n : A ≠ 0 := by rintro rfl; simp at le
    obtain ⟨x,r⟩ := t.exact_value (by decide) A.natDegree
      (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr n)
    have b' := h.2.gap _ x
    omega
  rw [z] at t

  obtain ⟨L,q⟩ := Gr.obtain (m:=2) (k:=1) (by decide : (0:ℤ)<3) (gap s)
    (fun i hi => by
      have a := t.strict_coeff (by decide) i hi (coeff_zero _)
      have d := h.2.gap i hi
      have f := jet_bound h.1 i hi
      by_cases H : 9 ≤ i
      · omega
      have I : i ≤ 8 := by omega
      interval_cases i <;> omega)
  have eq : L = C (L.coeff 5) * X^5 := by
    ext i
    rw [coeff_C_mul,coeff_X_pow]
    split_ifs with hi
    · subst i; rw [mul_one]
    rw [mul_zero]
    by_contra n
    obtain ⟨nz,r⟩ := q.exact_value (by decide) i n
    have d := h.2.gap i nz
    have f := jet_bound h.1 i nz
    omega
  exact ⟨_,q,eq⟩

lemma second_grid (cen : Center s u v w b p) (h : Jet s p)
    (g : Gr 3 2 1 (gap s) 0) :
    ∃ L, Gr 9 5 3 (gap s) L ∧ L = C (L.coeff 6) * X^6 ∧ L.coeff 6 ≠ 0 := by
  obtain ⟨A,t⟩ := Gr.obtain (m:=13) (k:=7) (by decide : (0:ℤ)<21) (gap s)
    (fun i hi => by
      have f := jet_bound h.1 i hi
      have d := h.2.gap i hi
      have a := g.strict_coeff (by decide) i hi (coeff_zero _)
      by_cases H : 9 ≤ i
      · omega
      have I : i ≤ 8 := by omega
      interval_cases i <;> omega)
  have z : A=0 := by
    apply cen.no_contact (by decide) (by decide) (by decide) t 21
    · intros; omega
    by_contra! le
    have n : A ≠ 0 := by rintro rfl; simp at le
    obtain ⟨x,r⟩ := t.exact_value (by decide) A.natDegree
      (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr n)
    have b' := h.2.gap _ x
    omega
  rw [z] at t

  obtain ⟨A,t2⟩ := Gr.obtain (m:=7) (k:=4) (by decide : (0:ℤ)<12) (gap s)
    (fun i hi => by
      have f := jet_bound h.1 i hi
      have d := h.2.gap i hi
      have a := t.strict_coeff (by decide) i hi (coeff_zero _)
      by_cases H : 9 ≤ i
      · omega
      have I : i ≤ 8 := by omega
      interval_cases i <;> omega)
  have z : A=0 := by
    apply cen.no_contact (by decide) (by decide) (by decide) t2 12
    · intros; omega
    by_contra! le
    have n : A ≠ 0 := by rintro rfl; simp at le
    obtain ⟨x,r⟩ := t2.exact_value (by decide) A.natDegree
      (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr n)
    have b' := h.2.gap _ x
    omega
  rw [z] at t2

  obtain ⟨L,q⟩ := Gr.obtain (m:=5) (k:=3) (by decide : (0:ℤ)<9) (gap s)
    (fun i hi => by
      have a := t2.strict_coeff (by decide) i hi (coeff_zero _)
      have d := h.2.gap i hi
      have f := jet_bound h.1 i hi
      by_cases H : 9 ≤ i
      · omega
      have I : i ≤ 8 := by omega
      interval_cases i <;> omega)
  have eq : L = C (L.coeff 6) * X^6 := by
    ext i
    rw [coeff_C_mul,coeff_X_pow]
    split_ifs with hi
    · subst i; rw [mul_one]
    rw [mul_zero]
    by_contra n
    obtain ⟨nz,r⟩ := q.exact_value (by decide) i n
    have d := h.2.gap i nz
    have f := jet_bound h.1 i nz
    omega
  refine ⟨_,q,eq,?_⟩
  intro nq
  rw [nq,map_zero,zero_mul] at eq
  rw [eq] at q

  obtain ⟨A,t3⟩ := Gr.obtain (m:=13) (k:=8) (by decide : (0:ℤ)<24) (gap s)
    (fun i hi => by
      have f := jet_bound h.1 i hi
      have d := h.2.gap i hi
      have a := q.strict_coeff (by decide) i hi (coeff_zero _)
      by_cases H : 9 ≤ i
      · omega
      have I : i ≤ 8 := by omega
      interval_cases i <;> omega)
  have z : A=0 := by
    apply cen.no_contact (by decide) (by decide) (by decide) t3 24
    · intros; omega
    by_contra! le
    have n : A ≠ 0 := by rintro rfl; simp at le
    obtain ⟨x,r⟩ := t3.exact_value (by decide) A.natDegree
      (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr n)
    have b' := h.2.gap _ x
    omega
  rw [z] at t3
  obtain ⟨_,j⟩ := Gr.obtain (m:=1) (k:=1) (by decide : (0:ℤ)<2) (gap s)
    (fun i hi => by
      have a := t3.strict_coeff (by decide) i hi (coeff_zero _)
      have d := h.2.gap i hi
      by_cases H : 9 ≤ i
      · omega
      have I : i ≤ 8 := by omega
      interval_cases i <;> omega)
  exact half_block cen j

end

/-! ## Initial forms with one correction term -/

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {x y : ℚ} {r t q d : K}

/-- First two layers. A single coefficient can occur in at most one
of the two layers, since its valuation is an integer. -/
def Twin (e k : ℤ) (x : ℚ) (r t : K) : Prop :=
  Slot e k x r ∧ (e ∣ k → t = 0) ∧ (¬ e ∣ k → Slot e (k+1) x t)

lemma Slot.no_weight (g : Slot e k x r) (n : ¬ e ∣ k) : r = 0 := by
  obtain ⟨a,b,c,d,f,j,rfl⟩ := g
  exact if_neg (fun eq => n ⟨a,eq⟩)

lemma Slot.next (he : 0 < e) (g : Slot e k x r) : ∃ t, Twin e k x r t := by
  by_cases p : e ∣ k
  · exact ⟨0,g,fun _ => rfl,fun n => False.elim (n p)⟩
  obtain ⟨t,f⟩ := Slot.raise he (show Slot e k x 0 by rwa [g.no_weight p] at g)
  exact ⟨t,g,fun h => False.elim (p h),fun _ => f⟩

lemma Twin.unique (he : 0 < e) (g : Twin e k x r t) (h : Twin e k x q d) : t = d := by
  by_cases p : e ∣ k
  · rw [g.2.1 p,h.2.1 p]
  exact Slot.unique he (g.2.2 p) (h.2.2 p)

lemma Twin.ofFirst (g : Slot e k x r) (p : e ∣ k) : Twin e k x r 0 :=
  ⟨g,fun _ => rfl,fun n => False.elim (n p)⟩

lemma Twin.ofSecond (he : 1 < e) (g : Slot e (k+1) x t) : Twin e k x 0 t := by
  refine ⟨g.lower (by omega),fun a => g.no_weight ?_,fun _ => g⟩
  intro b
  have n : e ∣ 1 := (add_sub_cancel_left k 1) ▸ (dvd_sub b a)
  have := Int.le_of_dvd (by decide : (0:ℤ)<1) n
  omega

lemma Twin.add (he : 0 < e) (g : Twin e k x r t) (h : Twin e k y q d) :
    Twin e k (x+y) (r+q) (t+d) :=
  ⟨Slot.add he g.1 h.1,fun a => by rw [g.2.1 a,h.2.1 a,add_zero],
    fun a => Slot.add he (g.2.2 a) (h.2.2 a)⟩

lemma Twin.mul (g : Twin e k x r t) (h : Twin e j y q d) :
    Twin e (k+j) (x*y) (r*q) (r*d+t*q) := by
  refine ⟨g.1.mul h.1,?_,?_⟩
  · intro dv
    by_cases b : e ∣ k
    · have a : e ∣ j := by simpa using dvd_sub dv b
      rw [g.2.1 b,h.2.1 a,zero_mul,mul_zero,add_zero]
    have a : ¬ e ∣ j := fun t => b (by simpa using dvd_sub dv t)
    rw [g.1.no_weight b,h.1.no_weight a,zero_mul,mul_zero,add_zero]
  intro nd
  by_cases a : e ∣ k
  · have b : ¬ e ∣ j := fun t => nd (dvd_add a t)
    rw [g.2.1 a,zero_mul,add_zero,add_assoc]
    exact g.1.mul (h.2.2 b)
  rw [g.1.no_weight a,zero_mul,zero_add,show k+j+1=k+1+j by omega]
  exact (g.2.2 a).mul h.1

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

lemma Twin.zero (he : 0 < e) (k : ℤ) : Twin e k 0 0 0 :=
  ⟨Slot.zero he _,fun _ => rfl,fun _ => Slot.zero he _⟩

lemma Twin.sum {α : Type} (he : 0 < e) (F : Finset α) (f : α → ℚ) (r t : α → K)
    (H : ∀ i ∈ F, Twin e k (f i) (r i) (t i)) :
    Twin e k (∑ i ∈ F, f i) (∑ i ∈ F, r i) (∑ i ∈ F, t i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using Twin.zero he k
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact Twin.add he (H i (by simp)) (ih (fun j hj => H j (by simp [hj])))

def Duo (e m k : ℤ) (p : ℚ[X]) (P Q : K[X]) : Prop :=
  ∀ i : ℕ, Twin e (k-m*i) (p.coeff i) (P.coeff i) (Q.coeff i)

variable {A B D : K[X]}

lemma Gr.next (he : 0 < e) (g : Gr e m k s S) : ∃ A, Duo e m k s S A := by
  classical
  choose r hr using fun i => Slot.next he (g i)
  refine ⟨∑ i ∈ s.support, monomial i (r i),?_⟩
  intro j
  rw [finsetSum_coeff]
  by_cases hj : j ∈ s.support
  · simpa [coeff_monomial,hj] using hr j
  have z : s.coeff j = 0 := by simpa using hj
  have n := g j
  rw [z] at n
  simpa [z,n.atZero,coeff_monomial,hj] using Twin.zero he (k-m*j)

lemma Duo.lead (g : Duo e m k s S A) : Gr e m k s S := fun i => (g i).1

lemma Duo.second (g : Duo e m k s S A) (i : ℕ) (n : ¬ e ∣ k-m*i) :
    Slot e (k+1-m*i) (s.coeff i) (A.coeff i) := by
  rw [show k+1-m*i = k-m*i+1 by ring]
  exact (g i).2.2 n

lemma Duo.next_nonzero (he : 0 < e) (g : Duo e m k s S A)
    (i : ℕ) (hi : A.coeff i ≠ 0) :
    s.coeff i ≠ 0 ∧ k+1-m*i = e*padicValRat 3 (s.coeff i) := by
  have n := g.second i (fun a => hi ((g i).2.1 a))
  have nz : s.coeff i ≠ 0 := by
    intro z
    rw [z] at n
    exact hi n.atZero
  refine ⟨nz,(n.le_value he nz).eq_or_lt.resolve_right ?_⟩
  exact fun l => hi (Slot.unique he n (Slot.strict nz l))

lemma Duo.unique (he : 0 < e) (g : Duo e m k s S A) (f : Duo e m k s L B) : A=B := by
  ext i
  exact Twin.unique he (g i) (f i)

lemma Duo.slack (he : 1 < e) (g : Gr e m (k+1) s S) : Duo e m k s 0 S := by
  intro i
  rw [coeff_zero]
  apply Twin.ofSecond he
  rw [show k-m*i+1 = k+1-m*i by ring]
  exact g i

lemma Duo.exact_slack (he : 1 < e) (g : Gr e m j s S) (lt : k+1 < j) :
    Duo e m k s 0 0 :=
  Duo.slack he (g.lower lt)

lemma Duo.add (he : 0 < e) (g : Duo e m k s S A) (h : Duo e m k u U B) :
    Duo e m k (s+u) (S+U) (A+B) := by
  intro i
  rw [coeff_add,coeff_add,coeff_add]
  exact Twin.add he (g i) (h i)

lemma Duo.mul (he : 0 < e) (g : Duo e m k s S A) (h : Duo e m j u U B) :
    Duo e m (k+j) (s*u) (S*U) (S*B+A*U) := by
  intro i
  rw [coeff_mul,coeff_mul,coeff_add,coeff_mul,coeff_mul,← Finset.sum_add_distrib]
  apply Twin.sum he
  rintro ⟨a,b⟩ hij
  have hij' : a+b=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  subst i
  rw [show k+j-m*((a+b:ℕ):ℤ) = (k-m*a)+(j-m*b) by push_cast; ring]
  exact (g a).mul (h b)

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {A B D : K[X]}

lemma Duo.sq (he : 0 < e) (g : Duo e m k s S A) :
    Duo e m (2*k) (s^2) (S^2) (2*S*A) := by
  rw [two_mul,pow_two,pow_two,show 2*S*A=S*A+A*S by ring]
  exact g.mul he g

lemma residue_three_poly : (3:K[X]) = 0 := by
  rw [← C_ofNat (R:=K) (n:=3),show (3:K) = 0 by decide,map_zero]

lemma Duo.cube (he : 0 < e) (g : Duo e m k s S A) :
    Duo e m (3*k) (s^3) (S^3) 0 := by
  rw [show 3*k=2*k+k by ring, pow_succ,pow_succ]
  have h := (g.sq he).mul he g
  rwa [show S^2*A+2*S*A*S=3*S^2*A by ring,residue_three_poly,zero_mul,zero_mul] at h

lemma Duo.const (he : 0 < e) (m : ℤ) {x : ℚ} {r : K}
    (g : Slot e k x r) (dv : e ∣ k) :
    Duo e m k (C x) (C r) 0 := by
  intro i
  rw [coeff_C,coeff_C,coeff_zero]
  split
  · subst i
    simpa using Twin.ofFirst g dv
  · exact Twin.zero he _

lemma Duo.two (he : 0 < e) (m : ℤ) : Duo e m 0 2 2 0 := by
  simpa only [Int.cast_ofNat,C_ofNat] using
    Duo.const he m (Slot.base (res_ofInt 2) e) (dvd_zero _)

lemma Duo.three (he : 0 < e) (m : ℤ) : Duo e m e 3 1 0 := by
  have g : Slot e e 3 1 := ⟨1,1,1,by simp,by simpa using res_ofInt 1,by simp,by simp⟩
  simpa only [C_ofNat, map_one] using Duo.const he m g (dvd_refl _)

lemma Duo.triple (he : 0 < e) (g : Duo e m 0 u U A)
    (h : Duo e m 0 v V B) (f : Duo e m 0 w W D) :
    Duo e m 0 (2*u*v*w) (2*U*V*W) (2*(A*V*W+U*B*W+U*V*D)) := by
  have z := (((Duo.two he m).mul he g).mul he h).mul he f
  convert z using 1 <;> ring

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {A B D T : K[X]}

lemma Center.correction (cen : Center s u v w b p)
    (he : 1 < e) (hm : 1 < m) (eq : 3*k = e)
    (h : Gr e m k (gap s) L) (lo : Gr e m 1 (gap s) T)
    (du : Duo e m 0 u U A) (dv : Duo e m 0 v V B) (dw : Duo e m 0 w W D) :
    T*(1+(U^2+V^2+W^2)) + 2*(U*A+V*B+W*D + A*V*W+U*B*W+U*V*D) = 0 := by
  have eh : 0 < e := by omega
  obtain ⟨R,dr⟩ := h.next eh
  have r := dr.cube eh
  rw [eq] at r
  have c0 : Duo e m 0 (C (s.coeff 0)) 1 0 := by
    simpa using Duo.const eh m (Slot.base cen.1.1 e) (dvd_zero e)
  have lg : Duo e m 0 (gap s) 0 T := Duo.slack he lo
  have gs := c0.add eh lg
  rw [gap_restore,add_zero,zero_add] at gs
  have tern3 := (Duo.three eh m).mul eh
    ((gs.mul eh (((du.sq eh).add eh (dv.sq eh)).add eh (dw.sq eh))).add eh
      (Duo.triple eh du dv dw))
  have lin := ((Duo.three eh m).mul eh (c0.sq eh)).mul eh lg
  have quad := Duo.exact_slack (k:=e) he (cen.cube_quadratic eh lo) (by omega)
  simp only [zero_mul,add_zero,mul_zero] at lin tern3
  have lhs := ((r.add eh quad).add eh lin).add eh tern3
  have step := eq_sub_iff_add_eq.mp cen.split
  unfold tern at step
  rw [add_comm,step] at lhs
  have q := Gr.three eh m
  have c := (q.mul q eh).mul (Gr.int eh m b) eh
  have x := (q.mul (Gr.int eh m p) eh).mul (Gr.varX eh m) eh
  have rhs : Duo e m e (motion b p) 0 0 := by
    have a := (Duo.exact_slack (k:=e) he c (by omega)).add eh
      (Duo.exact_slack he x (by omega))
    rwa [add_zero] at a
  have val := lhs.unique eh rhs
  convert val using 1
  ring

end

/-! ## Excluding the weight 5/9 -/

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

/-- At weight 1/2, compare the coefficients up to degree six. -/
def Front (k : ℤ) (s : ℚ[X]) (S : K[X]) :=
  ∀ i : ℕ, i ≤ 6 → Slot 2 (k-i) (s.coeff i) (S.coeff i)

lemma Gr.first (g : Gr 2 1 k s S) : Front k s S := by
  intro i _
  simpa only [one_mul] using g i

lemma Front.add (g : Front k s S) (f : Front k u U) :
    Front k (s+u) (S+U) := by
  intro i hi
  rw [coeff_add,coeff_add]
  exact Slot.add (by decide) (g i hi) (f i hi)

lemma Front.mul (g : Front k s S) (f : Front j u U) :
    Front (k+j) (s*u) (S*U) := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  apply Slot.sum (by decide)
  rintro ⟨a,b⟩ hij
  have hij' : a+b=i := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  subst i
  rw [show k+j-((a+b:ℕ):ℤ) = (k-a)+(j-b) by omega]
  exact (g a (by omega)).mul (f b (by omega))

lemma Front.mul_high (hz : s.coeff 0 = 0) (fz : u.coeff 0 = 0)
    (g : ∀ i : ℕ, i < 6 → ∃ r, Slot 2 (k-i) (s.coeff i) r)
    (f : ∀ i : ℕ, i < 6 → ∃ r, Slot 2 (j-i) (u.coeff i) r) :
    ∀ i : ℕ, i ≤ 6 → ∃ r, Slot 2 (k+j-i) ((s*u).coeff i) r := by
  intro i hi
  rw [coeff_mul]
  have a (x : ℕ × ℕ) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal i) :
      ∃ r, Slot 2 (k+j-i) (s.coeff x.1*u.coeff x.2) r := by
    have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases p : x.1=0
    · rw [p,hz,zero_mul]; exact ⟨_,Slot.zero (by decide) _⟩
    by_cases q : x.2=0
    · rw [q,fz,mul_zero]; exact ⟨_,Slot.zero (by decide) _⟩
    obtain ⟨_,r⟩ := g x.1 (by omega)
    obtain ⟨_,z⟩ := f x.2 (by omega)
    rw [show k+j-i = (k-x.1)+(j-x.2) by omega]
    exact ⟨_,r.mul z⟩
  choose! r hr using a
  exact ⟨_,Slot.sum (by decide) _ _ r hr⟩

lemma Front.tiny (h : Gr 9 5 3 (gap s) L) :
    Front 2 ((gap s)^3) 0 := by
  have f (i : ℕ) (hi : i < 6) :
      ∃ r, Slot 2 (1-i) ((gap s).coeff i) r := by
    by_cases z : (gap s).coeff i=0
    · rw [z]; exact ⟨_,Slot.zero (by decide) _⟩
    have b' := h.coeff_value (by decide) i z
    apply Slot.bound z
    omega
  have a := Front.mul_high (gap_zero s) (gap_zero s) f f
  have n : (gap s * gap s).coeff 0 = 0 := by rw [mul_coeff_zero,gap_zero,zero_mul]
  have z := Front.mul_high (k:=1+1) n (gap_zero s) (fun i hi => a i hi.le) f
  intro i hi
  obtain ⟨_,g⟩ := z i hi
  rw [pow_succ,pow_two,coeff_zero]
  exact g.lower (by omega)

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

lemma Slot.change_scale {x : ℚ} {r : K} (he : 0 < e) (hm : 0 < m)
    (h : Slot e (e*k) x r) : Slot m (m*k) x r := by
  obtain ⟨t,u,v,a,b,rfl,rfl⟩ := h
  refine ⟨t,u,v,mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ he).mp a) hm.le,b,rfl,?_⟩
  simp only [mul_right_inj' he.ne',mul_right_inj' hm.ne']

lemma Front.realize (f : ∀ i : ℕ, i ≤ 6 → ∃ z, Slot 2 (k-i) (s.coeff i) z) :
    ∃ S, Front k s S := by
  classical
  choose! z hz using f
  refine ⟨∑ i ∈ Finset.range 7, monomial i (z i),?_⟩
  intro i hi
  rw [finsetSum_coeff]
  simpa [coeff_monomial,Finset.mem_range,show i<7 by omega] using hz i hi

lemma Front.front_zero (h : Front 0 s S) (g : Gr 9 5 0 s U)
    (z : U.coeff 0 = 0) : X^2 ∣ S := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  interval_cases i
  · have a := h 0 (by decide)
    have b := g 0
    simp only [z,Nat.cast_zero,mul_zero,sub_zero] at a b
    exact Slot.unique (by decide) a (Slot.change_scale (k:=0) (by decide : (0:ℤ)<9)
      (by decide : (0:ℤ)<2) b)
  exact (h 1 (by decide)).no_weight (by decide)

lemma Front.four (h : Front 0 s S) (dv : X^2 ∣ S) (c : S.coeff 2 = 0) :
    X^4 ∣ S := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  by_cases a : i < 2
  · exact X_pow_dvd_iff.mp dv i a
  have t : i=2 ∨ i=3 := by omega
  rcases t with rfl|rfl
  · exact c
  exact (h 3 (by decide)).no_weight (by decide)

lemma Front.from_signed (g : Gr 9 5 0 s U) :
    ∃ S, Front 0 s S := by
  apply Front.realize
  intro i hi
  by_cases z : s.coeff i = 0
  · rw [z]; exact ⟨_,Slot.zero (by decide) _⟩
  have q := g.coeff_value (by decide) i z
  apply Slot.bound z
  omega

lemma Front.link {A : K[X]} (g : Duo 9 5 0 s U A) (h : Front 0 s S) :
    S.coeff 2 = A.coeff 2 := by
  have a := g.second 2 (by decide)
  apply Slot.unique (by decide) (h 2 (by decide))
  rw [show (0:ℤ)-(↑(2:ℕ)) = 2*(-1) by decide]
  apply Slot.change_scale (by decide : (0:ℤ)<9) (by decide)
  simpa using a

lemma Front.from_gap (h : Gr 9 5 3 (gap s) L) :
    Front 0 (gap s) (C (L.coeff 6)*X^6) := by
  intro i hi
  rw [coeff_C_mul,coeff_X_pow]
  split_ifs with eq
  · subst i
    rw [mul_one]
    rw [show (0:ℤ)-(↑(6:ℕ)) = 2*(-3) by decide]
    apply Slot.change_scale (by decide : (0:ℤ)<9) (by decide)
    convert h 6 using 1
    norm_num
  rw [mul_zero]
  by_cases z : (gap s).coeff i = 0
  · rw [z]; exact Slot.zero (by decide) _
  have q := h.coeff_value (by decide) i z
  apply Slot.strict z
  omega

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

lemma Front.sq (h : Front 0 s S) : Front 0 (s^2) (S^2) := by
  rw [pow_two,pow_two]
  exact h.mul h

lemma Center.short_identity (cen : Center s u v w b p)
    (q : Gr 9 5 3 (gap s) L) (hu : Front 0 u U) (hv : Front 0 v V)
    (hw : Front 0 w W) :
    let T := C (L.coeff 6)*X^6
    ∀ i : ℕ, i ≤ 6 →
      (T^2 + T + ((1+T)*(U^2+V^2+W^2)+2*U*V*W)).coeff i = 0 := by
  have he : (0:ℤ) < 2 := by decide
  have tr := Front.from_gap q
  have co := (Gr.trace_const he 1 cen.1.1).first
  have cs := co.add tr
  rw [gap_restore] at cs
  have three := (Gr.three he 1).first
  have l := (three.mul co.sq).mul tr
  have t := (three.mul co).mul tr.sq
  have tt := (cs.mul ((hu.sq.add hv.sq).add hw.sq)).add
    ((((Gr.two he 1).first.mul hu).mul hv).mul hw)
  have z := (((Front.tiny q).add t).add l).add (three.mul tt)
  have eq := eq_sub_iff_add_eq.mp cen.split
  unfold tern at eq
  rw [add_comm,eq] at z
  simp only [zero_add,one_mul,one_pow] at z
  have r := ((motion_half b p).lower (show (2:ℤ)<3 by decide)).first
  intro T i hi
  have u := Slot.unique (by decide) (z i hi) (r i hi)
  rwa [coeff_zero] at u

lemma coeff_multiply_min {a b : ℕ} (g : X^a ∣ S) (h : X^b ∣ U) :
    (S*U).coeff (a+b) = S.coeff a * U.coeff b := by
  obtain ⟨A,rfl⟩ := g
  obtain ⟨B,rfl⟩ := h
  rw [mul_mul_mul_comm,← pow_add]
  have aa : (X^a * A).coeff a = A.coeff 0 := by simpa using coeff_X_pow_mul A a 0
  have bb : (X^b * B).coeff b = B.coeff 0 := by simpa using coeff_X_pow_mul B b 0
  rw [aa,bb]
  simpa [mul_coeff_zero] using coeff_X_pow_mul (A*B) (a+b) 0

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

lemma X_dvd_mul {a b : ℕ} (g : X^a ∣ S) (h : X^b ∣ U) :
    X^(a+b) ∣ S*U := by rw [pow_add]; exact mul_dvd_mul g h

lemma X_dvd_sq {a : ℕ} (g : X^a ∣ S) : X^(a+a) ∣ S^2 := by
  rw [pow_two]; exact X_dvd_mul g g

lemma X_triple {a : ℕ} (u : X^a ∣ U) (v : X^a ∣ V) (w : X^a ∣ W) :
    X^(a+a+a) ∣ 2*U*V*W :=
  X_dvd_mul (X_dvd_mul (dvd_mul_of_dvd_right u _) v) w

lemma eq_four {T : K[X]} (z : X^6 ∣ T) (u : X^2 ∣ U) (v : X^2 ∣ V) (w : X^2 ∣ W)
    (eq : (T^2 + T + ((1+T)*(U^2+V^2+W^2)+2*U*V*W)).coeff 4 = 0) :
    U.coeff 2 ^ 2 + V.coeff 2 ^ 2 + W.coeff 2 ^ 2 = 0 := by
  have a := X_pow_dvd_iff.mp (X_dvd_sq z) 4 (by decide)
  have b' := X_pow_dvd_iff.mp z 4 (by decide)
  have c := X_pow_dvd_iff.mp (X_triple u v w) 4 (by decide)
  have d := X_pow_dvd_iff.mp (dvd_mul_of_dvd_left z (U^2+V^2+W^2)) 4 (by decide)
  rw [add_mul,one_mul,coeff_add,coeff_add,coeff_add,coeff_add,a,b',c,d,
    zero_add,zero_add,add_zero,add_zero,coeff_add,coeff_add] at eq
  have r {Q : K[X]} (h : X^2 ∣ Q) : (Q^2).coeff 4 = Q.coeff 2 ^ 2 := by
    rw [pow_two,pow_two]
    exact coeff_multiply_min h h
  rwa [r u,r v,r w] at eq

lemma eq_six {t : K} (u : X^4 ∣ U) (v : X^4 ∣ V) (w : X^4 ∣ W)
    (eq : let T := C t * X^6
          (T^2 + T + ((1+T)*(U^2+V^2+W^2)+2*U*V*W)).coeff 6 = 0) :
    t=0 := by
  have z : X^6 ∣ C t * X^6 := dvd_mul_left _ _
  have a := X_pow_dvd_iff.mp (X_dvd_sq z) 6 (by decide)
  have c := X_pow_dvd_iff.mp (X_triple u v w) 6 (by decide)
  have f := dvd_add (dvd_add (X_dvd_sq u) (X_dvd_sq v)) (X_dvd_sq w)
  have d := X_pow_dvd_iff.mp (dvd_mul_of_dvd_right f (1+C t*X^6)) 6 (by decide)
  simp only [coeff_add,a,c,d,zero_add,add_zero,coeff_C_mul,coeff_X_pow,↓reduceIte,mul_one] at eq
  exact eq

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

lemma Duo.monomials9 {A : K[X]} (du : Duo 9 5 0 u U A)
    (lo : Low 1 0 (-5) u) (z : U.coeff 0 = 0) :
    U = C (U.coeff 9) * X^9 ∧ A = C (A.coeff 2) * X^2 := by
  constructor
  · ext i
    rw [coeff_C_mul,coeff_X_pow]
    split_ifs with h
    · subst i; rw [mul_one]
    rw [mul_zero]
    by_cases b : i=0
    · rwa [b]
    by_contra hn
    obtain ⟨nz,r⟩ := du.lead.exact_value (by decide) i hn
    have d := lo.coeff i nz
    omega
  ext i
  rw [coeff_C_mul,coeff_X_pow]
  split_ifs with h
  · subst i; rw [mul_one]
  rw [mul_zero]
  by_contra hn
  obtain ⟨nz,r⟩ := du.next_nonzero (by decide) i hn
  have d := lo.coeff i nz
  omega

lemma sum_five {x y z t : K}
    (h : let U := C x * X^9
         let V := C y * X^9
         let W := C z * X^9
         1*(U^2+V^2+W^2)+2*U*V*W = -((C t * X^6)^3)) :
    x^2+y^2+z^2 = -(t^3) ∧ 2*x*y*z=0 := by
  have a : C (x^2+y^2+z^2) * X^18 + C (2*x*y*z) * X^27 = -(C (t^3) * X^18) := by
    simp only [map_add,map_mul,map_pow,C_ofNat]
    convert h using 1 <;> ring
  have g (n : ℕ) := congrArg (fun P : K[X] => P.coeff n) a
  constructor
  · simpa only [coeff_add,coeff_neg,coeff_C_mul,coeff_X_pow,coeff_zero,show (11:ℕ) ≠ 20 by decide,show (20:ℕ) ≠ 11 by decide,show (18:ℕ) ≠ 27 by decide,show (27:ℕ) ≠ 18 by decide,↓reduceIte,mul_one,mul_zero,zero_add,add_zero,neg_zero] using g 18
  simpa only [coeff_add,coeff_neg,coeff_C_mul,coeff_X_pow,coeff_zero,show (11:ℕ) ≠ 20 by decide,show (20:ℕ) ≠ 11 by decide,show (18:ℕ) ≠ 27 by decide,show (27:ℕ) ≠ 18 by decide,↓reduceIte,mul_one,mul_zero,zero_add,add_zero,neg_zero] using g 27

lemma sum_first {x y z a b c : K}
    (h : let U := C x * X^9
         let V := C y * X^9
         let W := C z * X^9
         let A := C a * X^2
         let B := C b * X^2
         let D := C c * X^2
         0*(1+(U^2+V^2+W^2)) + 2*(U*A+V*B+W*D+A*V*W+U*B*W+U*V*D) = 0) :
    2*(x*a+y*b+z*c)=0 ∧ 2*(a*y*z+x*b*z+x*y*c)=0 := by
  have d : C (2*(x*a+y*b+z*c)) * X^11 + C (2*(a*y*z+x*b*z+x*y*c)) * X^20 = 0 := by
    simp only [map_add,map_mul,C_ofNat]
    convert h using 1
    ring
  have f (n : ℕ) := congrArg (fun P : K[X] => P.coeff n) d
  constructor
  · simpa only [coeff_add,coeff_neg,coeff_C_mul,coeff_X_pow,coeff_zero,show (11:ℕ) ≠ 20 by decide,show (20:ℕ) ≠ 11 by decide,show (18:ℕ) ≠ 27 by decide,show (27:ℕ) ≠ 18 by decide,↓reduceIte,mul_one,mul_zero,zero_add,add_zero,neg_zero] using f 11
  simpa only [coeff_add,coeff_neg,coeff_C_mul,coeff_X_pow,coeff_zero,show (11:ℕ) ≠ 20 by decide,show (20:ℕ) ≠ 11 by decide,show (18:ℕ) ≠ 27 by decide,show (27:ℕ) ≠ 18 by decide,↓reduceIte,mul_one,mul_zero,zero_add,add_zero,neg_zero] using f 20

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

set_option maxHeartbeats 700000 in
lemma correction_vanish : ∀ x y z a b c : K,
    x^2+y^2+z^2 ≠ 0 → 2*x*y*z=0 → 2*(x*a+y*b+z*c)=0 →
    2*(a*y*z+x*b*z+x*y*c)=0 → a^2+b^2+c^2=0 → a=0 ∧ b=0 ∧ c=0 := by decide

theorem no_nine (cen : Center s u v w b p)
    (hu : Low 1 0 (-5) u) (hv : Low 1 0 (-5) v) (hw : Low 1 0 (-5) w)
    (h : Gr 9 5 3 (gap s) L) (f : L = C (L.coeff 6) * X^6)
    (nz : L.coeff 6 ≠ 0) : False := by
  obtain ⟨U,V,W,gu,gv,gw,zu,zv,zw,eq⟩ :=
    cen.contact (by decide) (by decide) (by decide) h
  have he : (0:ℤ) < 9 := by decide
  obtain ⟨A,du⟩ := gu.next he
  obtain ⟨B,dv⟩ := gv.next he
  obtain ⟨D,dw⟩ := gw.next he
  obtain ⟨x,a⟩ := du.monomials9 hu zu
  obtain ⟨y,b'⟩ := dv.monomials9 hv zv
  obtain ⟨z,c⟩ := dw.monomials9 hw zw
  have rel := cen.correction (by decide) (by decide) (by decide) h
    (h.lower (by decide)) du dv dw
  rw [x,y,z,f] at eq
  rw [x,y,z,a,b',c] at rel
  obtain ⟨n,r⟩ := sum_five (x:=U.coeff 9) (y:=V.coeff 9)
    (z:=W.coeff 9) (t:=L.coeff 6) eq
  obtain ⟨l,r'⟩ := sum_first (x:=U.coeff 9) (y:=V.coeff 9) (z:=W.coeff 9)
    (a:=A.coeff 2) (b:=B.coeff 2) (c:=D.coeff 2) rel
  obtain ⟨R,ur⟩ := Front.from_signed gu
  obtain ⟨T,vt⟩ := Front.from_signed gv
  obtain ⟨H,wh⟩ := Front.from_signed gw
  have short := cen.short_identity h ur vt wh
  have r2 := ur.front_zero gu zu
  have t2 := vt.front_zero gv zv
  have h2 := wh.front_zero gw zw
  have e4 := eq_four (T:=C (L.coeff 6)*X^6) (dvd_mul_left _ _) r2 t2 h2 (short 4 (by decide))
  have cap := correction_vanish _ _ _ _ _ _ (show U.coeff 9 ^ 2 + V.coeff 9 ^ 2 +
    W.coeff 9 ^ 2 ≠ 0 by rw [n]; exact neg_ne_zero.mpr (pow_ne_zero 3 nz)) r l r'
  rw [← Front.link du ur,← Front.link dv vt,← Front.link dw wh] at cap
  obtain ⟨cr,ct,ch⟩ := cap e4
  exact nz (eq_six (t:=L.coeff 6) (ur.four r2 cr) (vt.four t2 ct)
    (wh.four h2 ch) (short 6 (by decide)))

end

/-! ## Normalizing the initial forms at 2/3 -/

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

/-- Data for the local depth-five obstruction. -/
structure LocalCase (s u v w : ℚ[X]) (b p : ℤ) : Prop where
  cen : Center s u v w b p
  affine : ∃ a : ℤ, form s u v w = C ((1+9*a):ℚ)+C ((3*p):ℚ)*X
  sv : intVal s
  wu : Window 22 u
  wv : Window 22 v
  ww : Window 22 w
  hu : Low 1 0 (-5) u
  hv : Low 1 0 (-5) v
  hw : Low 1 0 (-5) w
  jet : Jet s p

lemma LocalCase.swap (h : LocalCase s u v w b p) : LocalCase s v u w b p := by
  have eq : form s v u w = form s u v w := by unfold form; ring
  obtain ⟨⟨⟨rs,ru,rv,rw'⟩,x,y⟩,z,t,a,c,d,hu,hv,hw,jt⟩ := h
  exact ⟨⟨⟨rs,rv,ru,rw'⟩,x,eq.trans y⟩,by rwa [eq],t,c,a,d,hv,hu,hw,jt⟩

lemma LocalCase.flip (h : LocalCase s u v w b p) : LocalCase s u w v b p := by
  have eq : form s u w v = form s u v w := by unfold form; ring
  obtain ⟨⟨⟨rs,ru,rv,rw'⟩,x,y⟩,z,t,a,c,d,hu,hv,hw,jt⟩ := h
  exact ⟨⟨⟨rs,ru,rw',rv⟩,x,eq.trans y⟩,by rwa [eq],t,a,d,c,hu,hw,hv,jt⟩

lemma intVal.neg (g : intVal s) : intVal (-s) := by
  intro z
  obtain ⟨n,h⟩ := g z
  exact ⟨-n,by rw [eval_neg,h,Int.cast_neg]⟩

lemma Low.neg (g : Low e m k s) : Low e m k (-s) := by
  obtain ⟨S,g⟩ := g
  exact ⟨_,g.neg⟩

lemma Window.neg {d : ℕ} (g : Window d s) : Window d (-s) := by
  obtain ⟨i,l,r,rfl⟩ := g
  exact ⟨i.neg,-l,r.neg,by rw [neg_comp]⟩

lemma res_neg_zero (g : residue (u.coeff 0) 0) : residue ((-u).coeff 0) 0 := by
  simpa using res_neg g

lemma LocalCase.sign (h : LocalCase s u v w b p) : LocalCase s (-u) v (-w) b p := by
  have eq : form s (-u) v (-w) = form s u v w := by unfold form; ring
  obtain ⟨⟨⟨rs,ru,rv,rw'⟩,x,y⟩,z,t,a,c,d,hu,hv,hw,jt⟩ := h
  exact ⟨⟨⟨rs,res_neg_zero ru,rv,res_neg_zero rw'⟩,x,eq.trans y⟩,by rwa [eq],t,
    a.neg,c,d.neg,hu.neg,hv,hw.neg,jt⟩

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

noncomputable def two_terms (x a : K) : K[X] := C x*X^3+C a*X^6

lemma short_shape (g : Gr 3 2 0 u U) (lo : Low 1 0 (-5) u)
    (z : U.coeff 0 = 0) : U = two_terms (U.coeff 3) (U.coeff 6) := by
  ext i
  simp only [two_terms,coeff_add,coeff_C_mul,coeff_X_pow]
  split_ifs with h h' <;> try omega
  · subst i; rw [mul_one,mul_zero,add_zero]
  · subst i; rw [mul_one,mul_zero,zero_add]
  rw [mul_zero,mul_zero,add_zero]
  by_cases b : i=0
  · rwa [b]
  by_contra hn
  obtain ⟨nz,r⟩ := g.exact_value (by decide) i hn
  have d := lo.coeff i nz
  omega

set_option maxHeartbeats 900000 in
lemma stage_signs :
    ∀ x y z a b t : K, t ≠ 0 → x^2+y^2+z^2 = 0 →
      2*(x*a+y*b+x*y*z) = 0 → a^2+b^2+2*z*(x*b+y*a) = 0 →
      2*a*b*z = -(t^3) →
      a ≠ 0 ∧ b ≠ 0 ∧ x*a=t ∧ y*b=t ∧ z*a*b=t := by decide

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

set_option maxHeartbeats 900000 in
lemma base_equations {t x y z a b c : K}
    (h : let U := two_terms x a
         let V := two_terms y b
         let W := two_terms z c
         1*(U^2+V^2+W^2)+2*U*V*W = -((C t * X^5)^3)) :
    x^2+y^2+z^2 = 0 ∧ 2*(x*a+y*b+z*c+x*y*z)=0 ∧
    a^2+b^2+c^2+2*(z*(x*b+y*a)+x*y*c)=0 ∧
    2*(a*b*z+x*b*c+a*y*c) = -(t^3) ∧ 2*a*b*c=0 := by
  have d : C (x^2+y^2+z^2)*X^6 + C (2*(x*a+y*b+z*c+x*y*z))*X^9 +
      C (a^2+b^2+c^2+2*(z*(x*b+y*a)+x*y*c))*X^12 +
      C (2*(a*b*z+x*b*c+a*y*c))*X^15 + C (2*a*b*c)*X^18 = -(C (t^3)*X^15) := by
    simp only [map_add,map_mul,map_pow,C_ofNat]
    simp only [two_terms] at h
    convert h using 1 <;> ring
  exact by
    refine ⟨?_,?_,?_,?_,?_⟩
    · have e := congrArg (fun P : K[X] => P.coeff 6) d
      norm_num only [coeff_C_mul,coeff_X_pow,coeff_neg,coeff_zero,coeff_add,mul_one,mul_zero,
        zero_add,add_zero,neg_zero,if_true,if_false] at e
      exact e
    · have e := congrArg (fun P : K[X] => P.coeff 9) d
      norm_num only [coeff_C_mul,coeff_X_pow,coeff_neg,coeff_zero,coeff_add,mul_one,mul_zero,
        zero_add,add_zero,neg_zero,if_true,if_false] at e
      exact e
    · have e := congrArg (fun P : K[X] => P.coeff 12) d
      norm_num only [coeff_C_mul,coeff_X_pow,coeff_neg,coeff_zero,coeff_add,mul_one,mul_zero,
        zero_add,add_zero,neg_zero,if_true,if_false] at e
      exact e
    · have e := congrArg (fun P : K[X] => P.coeff 15) d
      norm_num only [coeff_C_mul,coeff_X_pow,coeff_neg,coeff_zero,coeff_add,mul_one,mul_zero,
        zero_add,add_zero,neg_zero,if_true,if_false] at e
      exact e
    · have e := congrArg (fun P : K[X] => P.coeff 18) d
      norm_num only [coeff_C_mul,coeff_X_pow,coeff_neg,coeff_zero,coeff_add,mul_one,mul_zero,
        zero_add,add_zero,neg_zero,if_true,if_false] at e
      exact e

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

structure ContactData (s u v w : ℚ[X]) (b p : ℤ) (t x y z a d c : K) : Prop where
  fields : LocalCase s u v w b p
  nt : t ≠ 0
  gs : Gr 3 2 1 (gap s) (C t * X^5)
  gu : Gr 3 2 0 u (two_terms x a)
  gv : Gr 3 2 0 v (two_terms y d)
  gw : Gr 3 2 0 w (two_terms z c)

variable {t x y z r d c : K}

lemma ContactData.rules (h : ContactData s u v w b p t x y z r d c) :
    x^2+y^2+z^2 = 0 ∧ 2*(x*r+y*d+z*c+x*y*z)=0 ∧
    r^2+d^2+c^2+2*(z*(x*d+y*r)+x*y*c)=0 ∧
    2*(r*d*z+x*d*c+r*y*c) = -(t^3) ∧ 2*r*d*c=0 := by
  obtain ⟨U,V,W,gu,gv,gw,_,_,_,eq⟩ := h.fields.cen.contact
    (by decide) (by decide) (by decide) h.gs
  rw [gu.unique h.gu (by decide),gv.unique h.gv (by decide),gw.unique h.gw (by decide)] at eq
  exact base_equations eq

lemma ContactData.last_zero (h : ContactData s u v w b p t x y z r d c) :
    ∃ u v w x y z r d, ContactData s u v w b p t x y z r d 0 := by
  have a := h.rules.2.2.2.2
  rcases mul_eq_zero.mp a with rd|hc
  · rcases mul_eq_zero.mp rd with r'|hd
    · have hr := (mul_eq_zero.mp r').resolve_left (by decide)
      subst r
      exact ⟨v,w,u,_,_,_,_,_,h.fields.swap.flip,h.nt,h.gs,h.gv,h.gw,h.gu⟩
    subst d
    exact ⟨u,w,v,_,_,_,_,_,h.fields.flip,h.nt,h.gs,h.gu,h.gw,h.gv⟩
  subst c
  exact ⟨u,v,w,_,_,_,_,_,h⟩

lemma LocalCase.data (h : LocalCase s u v w b p) :
    ∃ u v w t x y z r d, ContactData s u v w b p t x y z r d 0 := by
  obtain ⟨L,g,f⟩ := first_grid h.cen h.jet
  have n : L.coeff 5 ≠ 0 := by
    intro z
    have eq : L=0 := by rw [f,z,map_zero,zero_mul]
    rw [eq] at g
    obtain ⟨_,a,c,d⟩ := second_grid h.cen h.jet g
    exact no_nine h.cen h.hu h.hv h.hw a c d
  obtain ⟨U,V,W,gu,gv,gw,zu,zv,zw,_⟩ :=
    h.cen.contact (by decide) (by decide) (by decide) g
  have g1 := short_shape gu h.hu zu
  have g2 := short_shape gv h.hv zv
  have g3 := short_shape gw h.hw zw
  rw [g1] at gu
  rw [g2] at gv
  rw [g3] at gw
  rw [f] at g
  have a : ContactData s u v w b p (L.coeff 5) _ _ _ _ _ _ := ⟨h,n,g,gu,gv,gw⟩
  obtain ⟨u',v',w',x,y,z,r,d,e⟩ := a.last_zero
  exact ⟨_,_,_,_,_,_,_,_,_,e⟩

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {t x y z r d c : K}

lemma neg_terms (g : Gr 3 2 0 u (two_terms x r)) :
    Gr 3 2 0 (-u) (two_terms (-x) (-r)) := by
  simpa only [two_terms,map_neg,neg_mul,neg_add] using g.neg

lemma ContactData.steps (h : ContactData s u v w b p t x y z r d 0) :
    r ≠ 0 ∧ d ≠ 0 ∧ x*r=t ∧ y*d=t ∧ z*r*d=t := by
  obtain ⟨q,f,g,l,_⟩ := h.rules
  simp only [mul_zero,add_zero,zero_pow (by decide : (2:ℕ)≠0)] at f g l
  rw [← mul_assoc 2 z] at g
  exact stage_signs x y z r d t h.nt q f g (by simpa only [mul_assoc] using l)

lemma unit_two (hr : r ≠ 0) : r = 1 ∨ r = -1 :=
  (by decide : ∀ r : K, r ≠ 0 → r = 1 ∨ r = -1) r hr

lemma ContactData.first_unit (h : ContactData s u v w b p t x y z r d 0) :
    ∃ u w x z, ContactData s u v w b p t x y z 1 d 0 := by
  rcases unit_two h.steps.1 with rfl|rfl
  · exact ⟨_,_,_,_,h⟩
  have g := neg_terms h.gu
  have f := neg_terms h.gw
  rw [neg_neg] at g
  rw [neg_zero] at f
  exact ⟨-u,-w,-x,-z,h.fields.sign,h.nt,h.gs,g,h.gv,f⟩

lemma ContactData.both_units (h : ContactData s u v w b p t x y z 1 d 0) :
    ∃ v w y z, ContactData s u v w b p t x y z 1 1 0 := by
  rcases unit_two h.steps.2.1 with rfl|rfl
  · exact ⟨_,_,_,_,h⟩
  have g := neg_terms h.gv
  have f := neg_terms h.gw
  rw [neg_neg] at g
  rw [neg_zero] at f
  exact ⟨-v,-w,-y,-z,h.fields.swap.sign.swap,h.nt,h.gs,h.gu,g,f⟩

abbrev Normal (s u v w : ℚ[X]) (b p : ℤ) (t : K) :=
  ContactData s u v w b p t t t t 1 1 0

lemma LocalCase.normalize (h : LocalCase s u v w b p) :
    ∃ u v w t, Normal s u v w b p t := by
  obtain ⟨_,v,_,t,_,_,_,_,_,h⟩ := h.data
  obtain ⟨u,_,x,_,h⟩ := h.first_unit
  obtain ⟨v,w,y,z,h⟩ := h.both_units
  obtain ⟨_,_,a,b,c⟩ := h.steps
  simp only [mul_one] at a b c
  subst x y z
  exact ⟨_,_,_,_,h⟩

end

/-! ## The first correction at 2/3 -/

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

noncomputable def triple_terms (r d c : K) : K[X] :=
  C r*X^2 + C d*X^5 + C c*X^8

lemma Duo.three_terms {A : K[X]} (du : Duo 3 2 0 u U A) (low : Low 1 0 (-5) u) :
    A = triple_terms (A.coeff 2) (A.coeff 5) (A.coeff 8) := by
  ext i
  simp only [triple_terms,coeff_add,coeff_C_mul,coeff_X_pow]
  split_ifs <;> try omega
  all_goals try (subst i; simp only [zero_add,add_zero,mul_one,mul_zero])
  rw [mul_zero,mul_zero,mul_zero,add_zero,add_zero]
  by_contra hn
  obtain ⟨nz,r⟩ := du.next_nonzero (by decide) i hn
  have d := low.coeff i nz
  omega

set_option maxHeartbeats 1600000 in
lemma correction_two : ∀ t r d c f g h : K,
    t ≠ 0 → 2*h = 0 →
    t + 2*t*(r+f) = 0 →
    2*t+2*(t*c+2*t*h+g) = 0 →
    2*(t*d+(1+t^2)*r+t*g+t^2*f) = 0 →
    3*t^3+2*(t*c+(1+t^2)*d+t*r+t*h+t^2*g+2*t*f) = 0 →
    4*t^2+2*((1+t^2)*c+t*d+t^2*h+2*t*g+f) = 0 →
    c=1 ∧ h=0 := by decide

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

set_option maxHeartbeats 1600000 in
lemma first_determined {t r d c f g h : K} (nt : t ≠ 0)
    (eq : let U := two_terms t 1
          let W := two_terms t 0
          let A := triple_terms r d c
          let D := triple_terms f g h
          C t * X^5*(1+(U^2+U^2+W^2)) + 2*((U+U*W)*A+(W+U^2)*D) = 0) :
    c=1 ∧ h=0 := by
  have F : C (t + 2*t*(r+f))*X^5 +
      C (2*(t*d+(1+t^2)*r+t*g+t^2*f))*X^8 +
      C (3*t^3+2*(t*c+(1+t^2)*d+t*r+t*h+t^2*g+2*t*f))*X^11 +
      C (4*t^2+2*((1+t^2)*c+t*d+t^2*h+2*t*g+f))*X^14 +
      C (2*t+2*(t*c+2*t*h+g))*X^17 +
      C (2*h)*X^20 = 0 := by
    simp only [map_add,map_mul,map_pow,C_ofNat,map_one]
    simp only [two_terms,triple_terms,map_one,map_zero] at eq
    convert eq using 1
    ring
  exact by
    apply correction_two t r d c f g h nt
    · have e := congrArg (fun P : K[X] => P.coeff 20) F
      norm_num only [coeff_C_mul,coeff_X_pow,coeff_neg,coeff_zero,coeff_add,mul_one,mul_zero,
        zero_add,add_zero,neg_zero,if_true,if_false] at e
      exact e
    · have e := congrArg (fun P : K[X] => P.coeff 5) F
      norm_num only [coeff_C_mul,coeff_X_pow,coeff_neg,coeff_zero,coeff_add,mul_one,mul_zero,
        zero_add,add_zero,neg_zero,if_true,if_false] at e
      exact e
    · have e := congrArg (fun P : K[X] => P.coeff 17) F
      norm_num only [coeff_C_mul,coeff_X_pow,coeff_neg,coeff_zero,coeff_add,mul_one,mul_zero,
        zero_add,add_zero,neg_zero,if_true,if_false] at e
      exact e
    · have e := congrArg (fun P : K[X] => P.coeff 8) F
      norm_num only [coeff_C_mul,coeff_X_pow,coeff_neg,coeff_zero,coeff_add,mul_one,mul_zero,
        zero_add,add_zero,neg_zero,if_true,if_false] at e
      exact e
    · have e := congrArg (fun P : K[X] => P.coeff 11) F
      norm_num only [coeff_C_mul,coeff_X_pow,coeff_neg,coeff_zero,coeff_add,mul_one,mul_zero,
        zero_add,add_zero,neg_zero,if_true,if_false] at e
      exact e
    · have e := congrArg (fun P : K[X] => P.coeff 14) F
      norm_num only [coeff_C_mul,coeff_X_pow,coeff_neg,coeff_zero,coeff_add,mul_one,mul_zero,
        zero_add,add_zero,neg_zero,if_true,if_false] at e
      exact e

lemma term_add (r d c x y z : K) :
    triple_terms r d c + triple_terms x y z = triple_terms (r+x) (d+y) (c+z) := by
  simp only [triple_terms,map_add]
  ring

lemma Normal.eighth {t : K} (hc : Normal s u v w b p t) {A B D : K[X]}
    (du : Duo 3 2 0 u (two_terms t 1) A) (dv : Duo 3 2 0 v (two_terms t 1) B)
    (dw : Duo 3 2 0 w (two_terms t 0) D) :
    A.coeff 8 + B.coeff 8 = 1 ∧ D.coeff 8 = 0 := by
  have f := hc.fields.cen.correction (by decide) (by decide) (by decide) hc.gs hc.gs du dv dw
  apply first_determined (r:=A.coeff 2+B.coeff 2) (d:=A.coeff 5+B.coeff 5)
    (f:=D.coeff 2) (g:=D.coeff 5) hc.nt
  dsimp only
  rw [← term_add,← du.three_terms hc.fields.hu,← dv.three_terms hc.fields.hv,
    ← dw.three_terms hc.fields.hw]
  convert f using 1
  ring

end

/-! ## The neighboring residue classes -/

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

noncomputable def kernel3 : K[X] := X^3-X
noncomputable def double3 : K[X] := kernel3*X

lemma quartic {c : K} (h : S.natDegree ≤ 4) (ev : ∀ r : K, S.eval r = c) :
    S = C c + kernel3 * (C (S.coeff 4)*X + C (S.coeff 3)) := by
  have e := S.as_sum_range_C_mul_X_pow' (show S.natDegree < 5 by omega)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at e
  have a := ev 1
  have b := ev (-1)
  have z : S.coeff 0 = c := by rw [coeff_zero_eq_eval_zero]; exact ev 0
  conv_lhs at a => rw [e]
  conv_lhs at b => rw [e]
  simp only [z,eval_add,eval_mul,eval_pow,eval_C,eval_X] at a b
  have n : (2:K) ≠ 0 := by decide
  have x : S.coeff 1 = -S.coeff 3 := by
    apply mul_left_cancel₀ n
    linear_combination a - b
  have y : S.coeff 2 = -S.coeff 4 := by
    apply mul_left_cancel₀ n
    linear_combination a + b
  conv_lhs => rw [e]
  rw [z,x,y,map_neg,map_neg]
  unfold kernel3
  ring

lemma field_cube (x : K) : x^3 = x := (by decide : ∀ x : K, x^3=x) x

lemma field_square {x : K} (n : x≠0) : x*x = 1 :=
  (by decide : ∀ x : K, x≠0 → x*x=1) x n

lemma cube_char (U V : K[X]) : (U+V)^3=U^3+V^3 := by
  rw [show (U+V)^3=U^3+V^3+3*(U^2*V+U*V^2) by ring,residue_three_poly,zero_mul,add_zero]

lemma kernel_shift (x : K) : kernel3.comp (X+C x) = kernel3 := by
  unfold kernel3
  rw [sub_comp,X_pow_comp,X_comp,cube_char,← map_pow,field_cube]
  ring

lemma move_quartic (h : S.natDegree ≤ 4) (ev : ∀ r : K, S.eval r = 0)
    (n : S.coeff 4 ≠ 0) : ∃ t : ℤ, S.comp (X+C (t:K)) = C (S.coeff 4)*double3 := by
  let d := -(S.coeff 4*S.coeff 3)
  have e : S.coeff 4*d+S.coeff 3=0 := by
    unfold d
    rw [mul_neg,← mul_assoc,field_square n,one_mul,neg_add_cancel]
  refine ⟨d.val,?_⟩
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  conv_lhs => rw [quartic h ev]
  rw [map_zero,zero_add,mul_comp,kernel_shift,add_comp,mul_comp,C_comp,X_comp,C_comp,
    mul_add (C (S.coeff 4)),add_assoc,← map_mul,← map_add,e,map_zero,add_zero]
  unfold double3
  ring

lemma kernel_ne : kernel3 ≠ 0 := by
  intro h
  have e := congrArg (fun a : K[X] => a.coeff 1) h
  simp [kernel3,coeff_X_pow] at e

lemma double_ne : double3 ≠ 0 := mul_ne_zero kernel_ne X_ne_zero

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {R : K[X]}

lemma eval_surjective (x : K) : ∃ z : ℤ, (z:K)=x :=
  ⟨x.val,by rw [Int.cast_natCast,ZMod.natCast_zmod_val]⟩

lemma nonzero_four (h : U.coeff 4 ≠ 0) : U ≠ 0 := by
  rintro rfl
  exact h (coeff_zero _)

lemma affine_ratio (i : U.natDegree ≤ 4) (j : V.natDegree ≤ 4)
    (es : ∀ r : K, S.eval r = 1) (eu : ∀ r : K, U.eval r = 0) (ev : ∀ r : K, V.eval r = 0)
    (n : U.coeff 4 ≠ 0) (f : S*(U^2+V^2)+2*U*V*W=0) :
    V = U ∨ V = -U := by
  have ns : S ≠ 0 := by intro z; have x := es 0; simp [z] at x
  have nv : V ≠ 0 := by
    rintro rfl
    simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero,mul_zero,zero_mul] at f
    exact (mul_ne_zero ns (pow_ne_zero 2 (nonzero_four n))) f
  let A := C (U.coeff 4)*X + C (U.coeff 3)
  let B := C (V.coeff 4)*X + C (V.coeff 3)
  have u' : U = kernel3*A := by simpa only [map_zero,zero_add] using quartic i eu
  have v' : V = kernel3*B := by simpa only [map_zero,zero_add] using quartic j ev
  have a : S*(A^2+B^2)+2*A*B*W=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 kernel_ne)
    rw [mul_zero]
    rw [u',v'] at f
    convert f using 1
    ring
  let x := -(U.coeff 4*U.coeff 3)
  have ax : A.eval x = 0 := by
    simp only [A,eval_add,eval_mul,eval_X,eval_C,x]
    rw [mul_neg,← mul_assoc,field_square n,one_mul,neg_add_cancel]
  have q := congrArg (eval x) a
  simp only [eval_add,eval_mul,eval_pow,eval_zero,es,ax,zero_pow (by decide : (2:ℕ) ≠ 0),
    mul_zero,zero_mul,zero_add,add_zero,one_mul] at q
  have bx : B.eval x = 0 := by by_contra e; exact pow_ne_zero 2 e q
  simp only [A,B,eval_add,eval_mul,eval_X,eval_C] at ax bx
  have d : V.coeff 4 ≠ 0 := by
    intro h
    rw [h,zero_mul,zero_add] at bx
    apply nv
    rw [v']
    simp [B,h,bx]
  have r : V.coeff 4 = U.coeff 4 ∨ V.coeff 4 = -U.coeff 4 :=
    (by decide : ∀ x y : K, x ≠ 0 → y ≠ 0 → x=y ∨ x = -y) _ _ d n
  rcases r with r|r
  · have g : V.coeff 3 = U.coeff 3 := by rw [r] at bx; exact add_left_cancel (bx.trans ax.symm)
    left
    rw [u',v']
    unfold A B
    rw [r,g]
  have g : V.coeff 3 = -U.coeff 3 := by
    rw [r] at bx
    linear_combination bx + ax
  right
  rw [u',v']
  unfold A B
  rw [r,g,map_neg,map_neg]
  ring

end

/-! ## A square modulo the square of a quartic -/

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

lemma double_eq : double3 = X^4-X^2 := by unfold double3 kernel3; ring
lemma double_zero (z : K) : double3.eval z = 0 := by
  simp only [double3,kernel3,eval_mul,eval_sub,eval_pow,eval_X,field_cube,sub_self,zero_mul]

lemma front4 {H : K[X]} {t : K}
    (d : double3^2 ∣ H^2-(1+C t*double3)) :
    H.coeff 0 ^ 2 = 1 ∧ H.coeff 1 = 0 ∧ H.coeff 2 = t*H.coeff 0 ∧ H.coeff 3 = 0 := by
  have q : (X:K[X])^4 ∣ double3^2 := by
    rw [double_eq,show (4:ℕ)=2*2 by decide,pow_mul]
    exact pow_dvd_pow_of_dvd (dvd_sub (dvd_pow_self _ (by decide)) (dvd_refl _)) _
  have c (i : ℕ) (hi : i<4) := X_pow_dvd_iff.mp (dvd_trans q d) i hi
  have a := c 0 (by decide)
  have b := c 1 (by decide)
  have e := c 2 (by decide)
  have f := c 3 (by decide)
  norm_num only [double_eq,show H^2 = H*H by ring,coeff_sub,coeff_add,coeff_one,coeff_C_mul,
    coeff_X_pow,coeff_C,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,Finset.sum_range_zero,zero_add,add_zero,zero_mul,mul_zero,
    one_mul,mul_one,sub_zero,zero_sub,if_true,if_false] at a b e f
  have key : ∀ x y z w r : K,
      x*x-1=0 → x*y+y*x=0 → x*z+y*y+z*x - r*(-1) = 0 →
      x*w+y*z+z*y+w*x=0 → x^2=1 ∧ y=0 ∧ z=r*x ∧ w=0 := by decide
  exact key _ _ _ _ _ a b e f

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

lemma double_tangent {H : K[X]} {t : K} (d : double3^2 ∣ H^2-(1+C t*double3))
    (z : K) : (H.eval z)^2 = 1 ∧ 2*H.eval z*(derivative H).eval z = t*(4*z^3-2*z) := by
  obtain ⟨L,d⟩ := d
  have f := congrArg (eval z) d
  have r := congrArg (eval z) (congrArg derivative d)
  have g : (derivative double3).eval z = 4*z^3-2*z := by
    rw [double_eq,map_sub,derivative_pow,derivative_pow,derivative_X]
    norm_num
  simp only [eval_sub,eval_add,eval_mul,eval_C,eval_one,eval_pow,double_zero,mul_zero,
    zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero] at f
  simp only [map_sub,map_add,derivative_mul,derivative_sq,derivative_one,derivative_C,
    eval_sub,eval_add,eval_mul,eval_C,eval_pow,g,double_zero,mul_zero,
    zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero,zero_add] at r
  exact ⟨sub_eq_zero.mp f,sub_eq_zero.mp r⟩

set_option maxHeartbeats 600000 in
lemma quintic_test {H : K[X]} {t : K} (deg : H.natDegree ≤ 5)
    (d : double3^2 ∣ H^2-(1+C t*double3)) : H.coeff 5 = 0 := by
  obtain ⟨n,h1,h2,h3⟩ := front4 d
  have e := H.as_sum_range_C_mul_X_pow' (show H.natDegree < 6 by omega)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,h1,h2,h3,map_zero,
    zero_mul,add_zero] at e
  have v (z : K) := double_tangent d z
  rw [e] at v
  have r := v 1
  have s := v (-1)
  norm_num only [map_add,derivative_C_mul_X_pow,eval_add,eval_mul,eval_pow,eval_C,eval_X,
    Nat.cast_ofNat,Nat.cast_zero,zero_mul,mul_zero,zero_add,add_zero] at r s
  have f : ∀ t a b c : K, a^2=1 →
      (∀ z : K, z=1 ∨ z= -1 →
       (a*z^0+t*a*z^2+b*z^4+c*z^5)^2=1 ∧
       2*(a*z^0+t*a*z^2+b*z^4+c*z^5)*(t*a*2*z^1+b*4*z^3+c*5*z^4) =
       t*(4*z^3-2*z)) → c=0 := by decide
  apply f t (H.coeff 0) (H.coeff 4) _ n
  intro z hz
  rcases hz with rfl|rfl
  · exact r
  · exact s

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {H R A : K[X]} {r t : K}

lemma shift_degree (P : K[X]) (z : K) : (P.comp (X+C z)).natDegree = P.natDegree := by
  rw [natDegree_comp,natDegree_X_add_C,mul_one]

lemma shift_faithful {z : K} (h : S.comp (X+C z) = U.comp (X+C z)) : S=U := by
  have q := congrArg (fun P : K[X] => P.comp (X-C z)) h
  simpa only [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X] using q

lemma double_root_trace (ds : S.natDegree ≤ 4) (ev : ∀ x : K, S.eval x = 1)
    (h : double3^2 ∣ S^3-1) :
    S = 1 + C (S.coeff 4)*double3 := by
  let B := (X^2-1)*(C (S.coeff 4)*X + C (S.coeff 3))
  have p : S = 1 + X*B := by
    conv_lhs => rw [quartic ds ev]
    unfold B kernel3
    rw [map_one]
    ring
  have r : (X:K[X])^4 ∣ double3^2 := by
    rw [double_eq,show (4:ℕ)=2*2 by decide,pow_mul]
    exact pow_dvd_pow_of_dvd (dvd_sub (dvd_pow_self _ (by decide)) (dvd_refl _)) _
  have d := dvd_trans r h
  rw [p,cube_char,one_pow,add_sub_cancel_left,mul_pow,show (4:ℕ)=3+1 by decide,
    pow_add,pow_one] at d
  have u : X ∣ B^3 := (mul_dvd_mul_iff_left (pow_ne_zero 3 X_ne_zero)).mp d
  obtain ⟨Q,q⟩ := u
  have a := congrArg (eval 0) q
  have b : S.coeff 3 = 0 := by
    by_contra n
    have t : B.eval 0 ≠ 0 := by simp [B,n]
    simp only [eval_pow,eval_mul,eval_X,zero_mul] at a
    exact (pow_ne_zero 3 t) a
  conv_lhs => rw [p]
  unfold B double3 kernel3
  rw [b,map_zero]
  ring

lemma simple_ratio (ds : S.natDegree ≤ 4) (i : A.natDegree ≤ 4)
    (ev : ∀ x : K, S.eval x = 1) (ea : ∀ x : K, A.eval x = 0)
    (na : A.coeff 4 ≠ 0) (eq : S^3-1=R*A^2) :
    ∃ t : K, S=1+C t*A ∧ R=C t*A := by
  obtain ⟨z,h⟩ := move_quartic i ea na
  have q := congrArg (fun P : K[X] => P.comp (X+C (z:K))) eq
  simp only [sub_comp,pow_comp,one_comp,mul_comp,h] at q
  let P := S.comp (X+C (z:K))
  have e : ∀ x, P.eval x = 1 := by intro x; unfold P; rw [eval_comp]; exact ev _
  have d : double3^2 ∣ P^3-1 := by
    unfold P
    rw [q,mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have g := double_root_trace (show P.natDegree ≤ 4 by unfold P; rwa [shift_degree]) e d
  let t := P.coeff 4 * A.coeff 4
  have s0 : S=1+C t*A := by
    apply shift_faithful (z:=(z:K))
    rw [add_comp,one_comp,mul_comp,C_comp,h,← mul_assoc,← map_mul,
      show t*A.coeff 4=P.coeff 4 by unfold t; rw [mul_assoc,field_square na,mul_one]]
    exact g
  refine ⟨t,s0,?_⟩
  rw [s0,cube_char,one_pow,add_sub_cancel_left,mul_pow,← map_pow,field_cube] at eq
  apply mul_right_cancel₀ (pow_ne_zero 2 (nonzero_four na))
  rw [← eq]
  ring

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

lemma quintic_closure {H A : K[X]} {t : K} (i : A.natDegree ≤ 4)
    (ea : ∀ x : K, A.eval x = 0) (na : A.coeff 4 ≠ 0)
    (dh : H.natDegree ≤ 5) (d : A^2 ∣ H^2 - (1 + C t*A)) : H.coeff 5=0 := by
  obtain ⟨z,h⟩ := move_quartic i ea na
  obtain ⟨Q,eq⟩ := d
  have q := congrArg (fun P : K[X] => P.comp (X+C (z:K))) eq
  simp only [sub_comp,pow_comp,one_comp,add_comp,mul_comp,C_comp,h] at q
  rw [← mul_assoc,← map_mul,mul_pow] at q
  have de : (H.comp (X+C (z:K))).natDegree ≤ 5 := by rwa [shift_degree]
  have ns : double3^2 ∣ (H.comp (X+C (z:K)))^2 - (1+C (t*A.coeff 4)*double3) :=
    by rw [q]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have g := quintic_test de ns
  by_contra n
  have deg : H.natDegree = 5 := by
    have := le_natDegree_of_ne_zero n
    omega
  have dn : (H.comp (X+C (z:K))).natDegree = 5 := (shift_degree _ _).trans deg
  have on : H.comp (X+C (z:K)) ≠ 0 := by intro f; rw [f,natDegree_zero] at dn; omega
  rw [← dn,coeff_natDegree] at g
  exact leadingCoeff_ne_zero.mpr on g

lemma cubic_lift (x : K) : ∃ y : ℤ, (y:K)=x ∧ y^3=y := by
  by_cases e : x=0
  · exact ⟨0,by simpa using e.symm,by norm_num⟩
  rcases unit_two e with rfl|rfl
  · exact ⟨1,by simp,by norm_num⟩
  exact ⟨-1,by simp,by norm_num⟩

end

/-! ## Lifting the equation by one power of three -/

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

abbrev Red (s : ℚ[X]) (S : K[X]) := Gr 1 0 0 s S

lemma red_one : Red 1 1 := by
  simpa using Gr.int (by decide : (0:ℤ)<1) 0 1

lemma red_two : Red 2 2 := Gr.two (by decide) 0

lemma red_three : Red 3 0 :=
  (Gr.three (by decide : (0:ℤ)<1) 0).lower (by decide)

lemma Red.plus (h : Red s S) (g : Red u U) : Red (s+u) (S+U) :=
  h.add g (by decide)

lemma Red.times (h : Red s S) (g : Red u U) : Red (s*u) (S*U) :=
  h.mul g (by decide)

lemma Red.divide (g : Red s 0) : ∃ u U, Red u U ∧ s=3*u := by
  let u := C (1/3:ℚ)*s
  have eq : s=3*u := by
    unfold u
    rw [← mul_assoc,← C_ofNat (R:=ℚ) (n:=3),← map_mul,
      show (3:ℚ)*(1/3) = 1 by norm_num,map_one,one_mul]
  obtain ⟨F,h⟩ := g.raise (by decide)
  rw [eq] at h
  exact ⟨_,_,Gr.scale_div (by decide) h,eq⟩

lemma Red.same (g : Red s S) (f : Red u S) : ∃ v V, Red v V ∧ s=u+3*v := by
  have q := g.sub f (by decide)
  rw [sub_self] at q
  obtain ⟨v,V,a,b⟩ := Red.divide q
  exact ⟨_,_,a,by linear_combination b⟩

lemma Red.cubes (g : Red s S) (f : Red u S) : ∃ v V, Red v V ∧ s^3=u^3+9*v := by
  obtain ⟨t,T,gt,eq⟩ := g.same f
  refine ⟨_,_, ((gt.times (f.pow0 2)).plus ((red_three.times f).times
    (gt.pow0 2))).plus (red_three.times (gt.pow0 3)),?_⟩
  rw [eq]
  ring

lemma low_affine (p q : ℤ) : Low 1 0 0 (C (q:ℚ)+C (p:ℚ)*X) := by
  have e : (0:ℤ)<1 := by decide
  exact ⟨_,(Gr.int e 0 q).add ((Gr.int e 0 p).mul (Gr.varX e 0) e) e⟩

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {r y h j' t g c : ℚ[X]} {R Y H J T G : K[X]}

lemma remove_three
    (eq : s^3 + 3*s*(h^2+w^2) + 2*r*y^2 + 6*r*h*y = 7+9*g)
    (cs : s^3=(1+c*y)^3+9*t) (cr : r=c*y+3*j') (cc : c^3=c) :
    c*y+c^2*y^2+c*y^3+3*t+s*(h^2+w^2)+2*j'*y^2+2*r*h*y=2+3*g := by
  apply mul_left_cancel₀ (show (3:ℚ[X])≠0 by norm_num)
  linear_combination eq - cs - 2*y^2*cr - y^3*cc

lemma mod_quadratic {c : K}
    (eq : C c * Y + C c ^ 2 * Y^2 + C c * Y^3 +
          (1+C c*Y)*(H^2+(-(1+C c*Y))^2)+2*J*Y^2+2*(C c*Y)*H*Y=2) :
    Y^2 ∣ H^2 - (1+C c*Y) := by
  have a : Y^2 ∣ C c*Y + (1+C c*Y)*H^2 - 1 := by
    rw [neg_sq,mul_add,← pow_succ',cube_char,one_pow,mul_pow] at eq
    refine ⟨-(C c^2+C c*Y+C c^3*Y+2*J+2*C c*H),?_⟩
    linear_combination eq
  obtain ⟨Q,f⟩ := a
  refine ⟨C c^2 * (H^2+1)+(1-C c*Y)*Q,?_⟩
  linear_combination (1-C c*Y)*f - C c*Y*residue_three_poly

lemma residue_lift {a : K} (gs : Red s (1+C a*Y)) (gh : Red h H)
    (gw : Red w (-(1+C a*Y))) (gr : Red r (C a*Y)) (gy : Red y Y) (gg : Red g G)
    (eq : s^3 + 3*s*(h^2+w^2) + 2*r*y^2 + 6*r*h*y = 7+9*g) :
    Y^2 ∣ H^2 - (1+C a*Y) := by
  obtain ⟨n,e,nn⟩ := cubic_lift a
  let c := C (n:ℚ)
  have gc : Red c (C a) := by rw [← e]; exact Gr.int (by decide) _ _
  have cc : c^3=c := by
    unfold c
    rw [← map_pow,← Int.cast_pow,nn]
  obtain ⟨t,T,gt,cs⟩ := gs.cubes (red_one.plus (gc.times gy))
  obtain ⟨j',J,gj,cr⟩ := gr.same (gc.times gy)
  have A := ((gc.times gy).plus (Red.times (gc.pow0 2) (gy.pow0 2))).plus (gc.times (gy.pow0 3))
  have B := (A.plus (red_three.times gt)).plus (gs.times (Red.plus (gh.pow0 2) (gw.pow0 2)))
  have D := (B.plus ((red_two.times gj).times (gy.pow0 2))).plus
    (((red_two.times gr).times gh).times gy)
  rw [remove_three eq cs cr cc] at D
  have F := D.unique (red_two.plus (red_three.times gg)) (by decide)
  simp only [zero_mul,add_zero] at F
  exact mod_quadratic F

end

/-! ## Matching the fourth and fifth coefficients -/

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {A B D : K[X]}

structure Mark (u : ℚ[X]) (A U : K[X]) : Prop where
  first : Gr 1 0 (-1) u A
  degree : A.natDegree ≤ 4
  vanish : ∀ r : K, A.eval r = 0
  parent : ∃ f, Gr 1 0 (-5) f U ∧ u = f.comp (3*X)
  atfour : A.coeff 4 = U.coeff 4

lemma mark_of (iu : intVal u) (hu : Gr 1 0 (-5) u U) (gu : Gr 1 1 (-1) u A) :
    Mark (u.comp (3*X)) A U := by
  have f := Gr.scale_iff.mp gu
  refine ⟨f,?_,?_,⟨u,hu,rfl⟩,(hu.same_coeff gu _ (by decide)).symm⟩
  · by_cases z : A=0
    · simp [z]
    have := hu.initial_degree gu z
    omega
  intro r
  obtain ⟨z,rfl⟩ := eval_surjective r
  have gi : Red (3*u.comp (3*X)) A := by
    simpa only [one_mul,add_neg_cancel] using ((Gr.three (by decide : (0:ℤ)<1) 0).mul f (by decide))
  have g := res_eval gi.bridge z
  obtain ⟨t,eq⟩ := (iu.compose intVal.triple) z
  rw [eval_mul,eval_ofNat,eq] at g
  have h := res_ofInt (3*t)
  rw [Int.cast_mul,Int.cast_ofNat,Int.cast_mul,Int.cast_ofNat,
    show (3:K)=0 by decide,zero_mul] at h
  exact res_unique g h

lemma Mark.neg (g : Mark u A U) : Mark (-u) (-A) (-U) := by
  refine ⟨g.first.neg,by rw [natDegree_neg]; exact g.degree,
    fun r => by rw [eval_neg,g.vanish,neg_zero],?_,by rw [coeff_neg,coeff_neg,g.atfour]⟩
  obtain ⟨f,i,rfl⟩ := g.parent
  exact ⟨-f,i.neg,by rw [neg_comp]⟩

lemma Mark.scaled (ma : Mark u A U) : Red (3*u) A := by
  simpa only [one_mul,add_neg_cancel] using (Gr.three (by decide : (0:ℤ)<1) 0).mul ma.first (by decide)

lemma Mark.diff (g : Mark u A U) (f : Mark v A V) :
    ∃ H, Red (u-v) H ∧ H.natDegree ≤ 5 ∧ H.coeff 5 = U.coeff 5-V.coeff 5 := by
  have q := g.first.sub f.first (by decide)
  rw [sub_self] at q
  obtain ⟨H,z⟩ := q.raise (by decide)
  have hh : Red (u-v) H := z
  obtain ⟨x,hx,rfl⟩ := g.parent
  obtain ⟨y,hy,rfl⟩ := f.parent
  rw [← sub_comp] at hh
  have p := Gr.scale_iff.mpr hh
  have d := hx.sub hy (by decide)
  refine ⟨_,z,?_,?_⟩
  · by_cases n : H=0
    · simp [n]
    have a := d.initial_degree p n
    omega
  rw [← d.same_coeff p 5 (by decide),coeff_sub]

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {A B D : K[X]} {hard : Prop}

structure Side (s u v w : ℚ[X]) (S : K[X]) (hard : Prop) : Prop where
  main : Red (form s u v w) 1
  step : hard → ∃ g G, Red g G ∧ form s u v w = 7+9*g
  trace : Red s S
  degree : S.natDegree ≤ 4
  eval : ∀ x : K, S.eval x = 1

lemma Side.flip (g : Side s u v w S hard) : Side s u w v S hard := by
  have e : form s u w v = form s u v w := by unfold form; ring
  exact ⟨by rw [e]; exact g.main,by rw [e]; exact g.step,g.trace,g.degree,g.eval⟩

lemma Side.signed (g : Side s u v w S hard) : Side s u (-v) (-w) S hard := by
  have e : form s u (-v) (-w) = form s u v w := by unfold form; ring
  exact ⟨by rw [e]; exact g.main,by rw [e]; exact g.step,g.trace,g.degree,g.eval⟩

lemma Side.product (g : Side s u v w S hard)
    (ma : Mark u A U) (mb : Mark v B V) (md : Mark w D W) : A*B*D=0 := by
  have f := g.main.sub (g.trace.cube (by decide)) (by decide)
  rw [tern_identity,add_sub_cancel_left] at f
  have t := Gr.scale_div (by decide) f
  have he : (0:ℤ)<1 := by decide
  have sq := ((ma.first.sq he).add (mb.first.sq he) he).add (md.first.sq he) he
  have e := ((g.trace.mul sq he).lower (show (-1:ℤ)+ -1 + -1 < 0 + 2*(-1) by decide)).add
    (Gr.triple he ma.first mb.first md.first) he
  rw [zero_add] at e
  have n := e.unique (t.lower (by decide)) he
  rw [mul_assoc 2,mul_assoc 2] at n
  exact (mul_eq_zero.mp n).resolve_left gr_two

lemma Side.leading (g : Side s u v w S hard)
    (ma : Mark u A U) (mb : Mark v B V) (gw : Red w D) :
    S*(A^2+B^2)+2*A*B*D=0 := by
  have he : (0:ℤ)<1 := by decide
  have f := g.main.sub (g.trace.cube he) he
  rw [tern_identity,add_sub_cancel_left] at f
  have t := Gr.scale_div he f
  have sq := ((ma.first.sq he).add (mb.first.sq he) he).add
    ((gw.sq he).lower (by decide)) he
  have e := (g.trace.mul sq he).add (Gr.triple he ma.first mb.first gw) he
  rw [add_zero] at e
  exact e.unique (t.lower (by decide)) he

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {h r y : ℚ[X]} {H A R B D : K[X]} {hard : Prop}

lemma Side.same_sign (g : Side s u v w S hard)
    (ma : Mark u A U) (mb : Mark v A V) (gw : Red w D) (na : A.coeff 4≠0) :
    D = -S := by
  have f := g.leading ma mb gw
  have e : 2*A^2*(D+S)=0 := by convert f using 1; ring
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e).resolve_left
    (mul_ne_zero gr_two (pow_ne_zero 2 (nonzero_four na))))

lemma decompose_child (d : s+w=3*r) :
    form s u v w = s^3+3*s*((u-v)^2+w^2)+2*r*(3*v)^2+6*r*(u-v)*(3*v) := by
  unfold form
  linear_combination 6*u*v*d

lemma reduce_child (gs : Red s S) (gh : Red h H) (gw : Red w D)
    (gr : Red r R) (gy : Red y A)
    (f : Red (s^3+3*s*(h^2+w^2)+2*r*y^2+6*r*h*y) 1) :
    S^3-1=R*A^2 := by
  have h6 : Red 6 0 := by
    have g := red_three.times red_two
    rwa [show (3:ℚ[X])*2=6 by ring,zero_mul] at g
  have p := Red.plus (gs.pow0 3)
    ((red_three.times gs).times (Red.plus (gh.pow0 2) (gw.pow0 2)))
  have q := (p.plus ((red_two.times gr).times (gy.pow0 2))).plus
    (((h6.times gr).times gh).times gy)
  have b' := q.unique f (by decide)
  simp only [zero_mul,add_zero] at b'
  linear_combination b' - R*A^2*residue_three_poly

lemma Side.fifth_equal (g : Side s u v w S hard)
    (ma : Mark u A U) (mb : Mark v A V) (gw : Red w D)
    (na : A.coeff 4≠0) (hh : hard) :
    U.coeff 5=V.coeff 5 := by
  have eg := g.same_sign ma mb gw na
  rw [eg] at gw
  obtain ⟨H,gh,dh,n⟩ := ma.diff mb
  have f := g.trace.plus gw
  rw [add_neg_cancel] at f
  obtain ⟨r,R,gr,sr⟩ := Red.divide f
  have q := g.main
  obtain ⟨l,L,gl,m⟩ := g.step hh
  rw [decompose_child (u:=u) (v:=v) sr] at q m
  have h := reduce_child g.trace gh gw gr mb.scaled q
  obtain ⟨a,sa,ra⟩ := simple_ratio g.degree ma.degree g.eval ma.vanish na h
  have gs := g.trace
  rw [sa] at gs gw
  rw [ra] at gr
  have id := residue_lift gs gh gw gr mb.scaled gl m
  have z := quintic_closure ma.degree ma.vanish na dh id
  exact sub_eq_zero.mp (n.symm.trans z)

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {A B D : K[X]} {hard : Prop}

def MatchAt (hard : Prop) (U V : K[X]) :=
  U.coeff 4 = V.coeff 4 ∧ (hard → U.coeff 5 = V.coeff 5)

def MatchEither (hard : Prop) (U V : K[X]) :=
  MatchAt hard U V ∨ MatchAt hard U (-V)

lemma Side.either_sign (g : Side s u v w S hard)
    (ma : Mark u A U) (mb : Mark v B V) (gw : Red w D) (n : U.coeff 4≠0) :
    MatchEither hard U V := by
  have na : A.coeff 4 ≠ 0 := by rwa [ma.atfour]
  rcases affine_ratio ma.degree mb.degree g.eval ma.vanish mb.vanish na
      (g.leading ma mb gw) with rfl|eq
  · exact Or.inl ⟨ma.atfour.symm.trans mb.atfour,g.fifth_equal ma mb gw na⟩
  have m := mb.neg
  rw [eq,neg_neg] at m
  exact Or.inr ⟨ma.atfour.symm.trans m.atfour,g.signed.fifth_equal ma m gw.neg na⟩

lemma Side.match_one (g : Side s u v w S hard)
    (ma : Mark u A U) (mb : Mark v B V) (md : Mark w D W) (n : U.coeff 4≠0) :
    MatchEither hard U V ∨ MatchEither hard U W := by
  have na := nonzero_four (show A.coeff 4 ≠ 0 by rwa [ma.atfour])
  rcases mul_eq_zero.mp (g.product ma mb md) with ab|d
  · have b' := (mul_eq_zero.mp ab).resolve_left na
    have h := mb.first
    rw [b'] at h
    obtain ⟨_,r⟩ := h.raise (by decide)
    exact Or.inr (g.flip.either_sign ma md r n)
  have h := md.first
  rw [d] at h
  obtain ⟨_,r⟩ := h.raise (by decide)
  exact Or.inl (g.either_sign ma mb r n)

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {hard : Prop}

lemma trace_eval_unit (gs : Red s S) (f : Red (form s u v w) 1)
    (sv : intVal s) (uv : intVal u) (vv : intVal v) (wv : intVal w) (r : K) :
    S.eval r = 1 := by
  obtain ⟨z,rfl⟩ := eval_surjective r
  obtain ⟨a,ea⟩ := sv z
  obtain ⟨x,ex⟩ := uv z
  obtain ⟨y,ey⟩ := vv z
  obtain ⟨t,et⟩ := wv z
  let q : ℤ := a^3+3*a*(x^2+y^2+t^2)+6*x*y*t
  have fe : (form s u v w).eval (z:ℚ) = (q:ℚ) := by
    simp only [form,eval_add,eval_mul,eval_pow,eval_ofNat,ea,ex,ey,et]
    unfold q
    push_cast
    rfl
  have d := res_eval f.bridge z
  rw [fe,eval_one] at d
  have e := res_eval gs.bridge z
  rw [ea] at e
  rw [res_unique e (res_ofInt a),res_unique d (res_ofInt q)]
  exact trace_congruent _ _ _ _ _ rfl

lemma side_origin (hs : Low 1 0 (-4) s) (sv : intVal s)
    (uv : intVal u) (vv : intVal v) (wv : intVal w)
    (hu : Gr 1 0 (-5) u U) (hv : Gr 1 0 (-5) v V) (hw : Gr 1 0 (-5) w W)
    (f : Red ((form s u v w).comp (3*X)) 1)
    (step : hard → ∃ g G, Red g G ∧ (form s u v w).comp (3*X)=7+9*g) (n : U.coeff 4≠0) :
    MatchEither hard U V ∨ MatchEither hard U W := by
  rw [← form_comp] at f step
  obtain ⟨A,gu⟩ := uv.restrict ⟨_,hu⟩ 4 1 fact4 (by decide)
  obtain ⟨B,gv⟩ := vv.restrict ⟨_,hv⟩ 4 1 fact4 (by decide)
  obtain ⟨D,gw⟩ := wv.restrict ⟨_,hw⟩ 4 1 fact4 (by decide)
  have mu := mark_of uv hu gu
  have mv := mark_of vv hv gv
  have mw := mark_of wv hw gw
  obtain ⟨S,gs⟩ := trace_low ⟨_,f⟩ (show (-1:ℤ)<0 by decide) ⟨_,mu.first⟩ ⟨_,mv.first⟩ ⟨_,mw.first⟩
  have t := intVal.triple
  have ev := trace_eval_unit gs f (sv.compose t) (uv.compose t) (vv.compose t) (wv.compose t)
  have ns : S ≠ 0 := by intro h; have a := ev 0; simp [h] at a
  obtain ⟨L,q⟩ := hs
  have d := q.initial_degree (Gr.scale_iff.mpr gs) ns
  have sd : Side _ _ _ _ _ hard := ⟨f,step,gs,by omega,ev⟩
  exact sd.match_one mu mv mw n

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

noncomputable def move (U : K[X]) (z : ℤ) := U.comp (X+C (z:K))

lemma move_neg (U : K[X]) (z : ℤ) : move (-U) z = -(move U z) := by
  unfold move; rw [neg_comp]

lemma side_affine (a p z : ℤ)
    (e : form s u v w = C ((1+9*a):ℚ)+C ((3*p):ℚ)*X) :
    (form (s.comp (X+C (z:ℚ))) (u.comp (X+C (z:ℚ)))
      (v.comp (X+C (z:ℚ))) (w.comp (X+C (z:ℚ)))).comp (3*X) =
        1+3*C ((p*z:ℤ):ℚ)+9*(C (a:ℚ) + C (p:ℚ)*X) := by
  rw [form_comp,e,add_comp,C_comp,mul_comp,C_comp,X_comp,add_comp,C_comp,
    mul_comp,C_comp,add_comp,C_comp,X_comp]
  rw [Int.cast_mul]
  simp only [map_add,map_mul,map_one,C_ofNat]
  ring

lemma LocalCase.at_neighbor (h : LocalCase s u v w b p) (z : ℤ)
    (hu : Gr 1 0 (-5) u U) (hv : Gr 1 0 (-5) v V) (hw : Gr 1 0 (-5) w W)
    (n : (move U z).coeff 4 ≠ 0) :
    MatchEither ((p:K)*z = -1) (move U z) (move V z) ∨
    MatchEither ((p:K)*z = -1) (move U z) (move W z) := by
  have r := intVal.shift z
  obtain ⟨a,e⟩ := h.affine
  have q := side_affine a p z e
  refine side_origin (h.jet.2.shift z) (h.sv.compose r) (h.wu.1.compose r)
    (h.wv.1.compose r) (h.ww.1.compose r) (hu.shift z) (hv.shift z) (hw.shift z) ?_ ?_ n
  · obtain ⟨G,g⟩ := low_affine p a
    have y := (red_one.plus (red_three.times (Gr.int (by decide) 0 (p*z)))).plus
      ((red_three.times red_three).times g)
    rw [q,show (9:ℚ[X])=3*3 by norm_num]
    simpa only [zero_mul,add_zero] using y
  intro hz
  have hd : (3:ℤ) ∣ p*z+1 := by
    apply cast_dvd_three
    rw [Int.cast_add,Int.cast_one,Int.cast_mul,hz,neg_add_cancel]
  obtain ⟨k,eq⟩ := hd
  obtain ⟨G,g⟩ := low_affine p (a+k-1)
  refine ⟨_,_,g,?_⟩
  have f : p*z=3*k-1 := by omega
  rw [q,f]
  push_cast
  simp only [map_mul,map_sub,map_add,C_ofNat,map_one]
  ring

end

/-! ## Proportionality by root multiplicities -/

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

lemma fact_three : padicValNat 3 (3:ℕ).factorial ≤ 1 := by
  by_contra! h
  have hz := (padicValNat_dvd_iff_le (p:=3) (n:=2) (Nat.factorial_ne_zero 3)).mpr h
  exact (by decide : ¬ (3:ℕ)^2 ∣ (3:ℕ).factorial) hz

structure Peak (U : K[X]) : Prop where
  degree : U.natDegree ≤ 17
  central : X^8 ∣ U
  shifted : ∀ z : ℤ, X^4 ∣ move U z

lemma peak_of {A : K[X]} (wu : Window 22 u) (gu : Gr 1 0 (-5) u U)
    (du : Gr 3 2 0 u A) : Peak U := by
  refine ⟨?_,?_,?_⟩
  · by_cases z : U=0
    · simp [z]
    have a := wu.degree gu z
    omega
  · apply X_pow_dvd_iff.mpr
    intro i hi
    by_contra n
    obtain ⟨a,b⟩ := gu.exact_value (by decide) _ n
    have d := du.coeff_value (by decide) _ a
    omega
  intro z
  exact (wu.1.compose (intVal.shift z)).order (gu.shift z) 3 1 fact_three (by decide)

lemma Peak.sub (a : Peak U) (b : Peak V) : Peak (U-V) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le a.degree b.degree),dvd_sub a.central b.central,?_⟩
  intro z
  unfold move
  rw [sub_comp]
  exact dvd_sub (a.shifted z) (b.shifted z)

lemma Peak.neg (a : Peak U) : Peak (-U) := by
  exact ⟨by rw [natDegree_neg];exact a.degree,dvd_neg.mpr a.central,
    fun z => by rw [move_neg]; exact dvd_neg.mpr (a.shifted z)⟩

lemma Peak.five (g : Peak U) (z : ℤ) (h : (move U z).coeff 4=0) :
    X^5 ∣ move U z := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  by_cases b : i=4
  · rwa [b]
  exact X_pow_dvd_iff.mp (g.shifted z) i (by omega)

lemma Peak.empty (g : Peak U) (hp : (p:K)≠0) (i j : ℕ) (n : 10 ≤ i+j)
    (d : X^i ∣ move U p) (e : X^j ∣ move U (-p)) : U=0 := by
  by_contra u
  obtain ⟨_,b',c⟩ := unit_mod p hp
  have a := three_roots u hp b' c g.central d e
  have f := g.degree
  omega

lemma Peak.rigid (a : Peak U) (b : Peak V) (hp : (p:K)≠0)
    (d : MatchAt True (move U (-p)) (move V (-p))) : U=V := by
  have h := a.sub b
  apply sub_eq_zero.mp
  apply h.empty hp 4 6 (by decide) (h.shifted p)
  apply X_pow_dvd_iff.mpr
  intro i hi
  by_cases g : i < 4
  · exact X_pow_dvd_iff.mp (h.shifted _) i g
  rw [move,sub_comp,coeff_sub]
  rcases (show i=4 ∨ i=5 by omega) with rfl|rfl
  · exact sub_eq_zero.mpr d.1
  exact sub_eq_zero.mpr (d.2 trivial)

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

lemma LocalCase.top (h : LocalCase s u v w b p)
    (hu : Gr 1 0 (-5) u U) (hv : Gr 1 0 (-5) v V) (hw : Gr 1 0 (-5) w W) :
    U=0 ∨ V=0 ∨ W=0 := by
  have he : (0:ℤ)<1 := by decide
  obtain ⟨L,f⟩ := h.cen.base 0 (by decide)
  obtain ⟨S,gs⟩ := h.jet.2
  have sq := ((hu.sq he).add (hv.sq he) he).add (hw.sq he) he
  have ter := ((gs.mul sq he).lower (show (-5:ℤ)+ -5 + -5 < -4 + 2*(-5) by decide)).add
    (Gr.triple he hu hv hw) he
  have a := ((gs.cube he).lower (show (1:ℤ)+(-5+ -5+ -5) < 3*(-4) by decide)).add
    ((Gr.three he 0).mul ter he) he
  rw [← tern,← tern_identity,zero_add,one_mul,zero_add] at a
  have r := a.unique (f.lower (by decide)) he
  simpa only [mul_eq_zero,or_assoc,gr_two,false_or] using r

def Rel (U V : K[X]) := U=V ∨ U= -V

lemma MatchEither.nonzero {hard : Prop} (f : MatchEither hard U V) (n : U.coeff 4 ≠ 0) :
    V.coeff 4 ≠ 0 := by
  intro z
  apply n
  rcases f with a|a
  · exact a.1.trans z
  rw [a.1,coeff_neg,z,neg_zero]

lemma close_hard (a : Peak U) (b : Peak V) (hp : (p:K)≠0)
    (f : MatchEither ((p:K)*((-p:ℤ):K) = -1) (move U (-p)) (move V (-p))) :
    Rel U V := by
  have h : (p:K)*((-p:ℤ):K) = -1 := by
    rw [Int.cast_neg,mul_neg,field_square hp]
  rcases f with x|x
  · exact Or.inl (a.rigid b hp ⟨x.1,fun _ => x.2 h⟩)
  have d : MatchAt True (move U (-p)) (move (-V) (-p)) := by
    rw [move_neg]
    exact ⟨x.1,fun _ => x.2 h⟩
  exact Or.inr (a.rigid b.neg hp d)

lemma close_soft (a : Peak U) (b : Peak V) (hp : (p:K)≠0)
    (c : (move U (-p)).coeff 4=0) (d : (move V (-p)).coeff 4=0)
    (f : MatchEither ((p:K)*p = -1) (move U p) (move V p)) :
    Rel U V := by
  have key (L : K[X]) (m : Peak L) (h : (move L (-p)).coeff 4=0)
      (y : (move U p).coeff 4=(move L p).coeff 4) : U=L := by
    have r := a.sub m
    apply sub_eq_zero.mp
    apply r.empty hp 5 5 (by decide) (r.five _ ?_) (r.five _ ?_)
    · rw [move,sub_comp,coeff_sub]
      exact sub_eq_zero.mpr y
    rw [move,sub_comp,coeff_sub]
    exact sub_eq_zero.mpr (c.trans h.symm)
  rcases f with x|x
  · exact Or.inl (key V b d x.1)
  exact Or.inr (key (-V) b.neg (by rw [move_neg,coeff_neg,d,neg_zero])
    (by rw [move_neg]; exact x.1))

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

lemma not_top_zero {z : ℤ} (h : (move V z).coeff 4 ≠ 0) : V≠0 := by
  rintro rfl
  exact h (by simp [move])

lemma LocalCase.vanish_second (h : LocalCase s u v w b p)
    (hu : Gr 1 0 (-5) u U) (hv : Gr 1 0 (-5) v V) (hw : Gr 1 0 (-5) w W)
    (n : U ≠ 0) (zero : (move U (-p)).coeff 4=0) : (move V (-p)).coeff 4=0 := by
  by_contra nv
  rcases h.swap.at_neighbor (-p) hv hu hw nv with f|f
  · exact f.nonzero nv zero
  rcases h.top hu hv hw with q|q|q
  · exact n q
  · exact not_top_zero nv q
  exact not_top_zero (f.nonzero nv) q

theorem LocalCase.partner (h : LocalCase s u v w b p)
    (hu : Gr 1 0 (-5) u U) (hv : Gr 1 0 (-5) v V) (hw : Gr 1 0 (-5) w W)
    (a : Peak U) (d : Peak V) (f : Peak W) (n : U≠0) :
    Rel U V ∨ Rel U W := by
  have hp := h.cen.2.1
  by_cases z : (move U (-p)).coeff 4 = 0
  · have nv := h.vanish_second hu hv hw n z
    have nw := h.flip.vanish_second hu hw hv n z
    have r : (move U p).coeff 4 ≠ 0 :=
      fun q => n (a.empty hp 5 5 (by decide) (a.five _ q) (a.five _ z))
    rcases h.at_neighbor p hu hv hw r with e|e
    · exact Or.inl (close_soft a d hp z nv e)
    exact Or.inr (close_soft a f hp z nw e)
  rcases h.at_neighbor (-p) hu hv hw z with e|e
  · exact Or.inl (close_hard a d hp e)
  exact Or.inr (close_hard a f hp e)

lemma Rel.zero {i : ℕ} (r : Rel U V) (v : V.coeff i = 0) : U.coeff i = 0 := by
  rcases r with e|e
  · rwa [e]
  rw [e,coeff_neg,v,neg_zero]

lemma Rel.minus (r : Rel U V) (a : U.coeff 8 + V.coeff 8=1) :
    U.coeff 8= -1 ∧ V.coeff 8= -1 := by
  rcases r with rfl|rfl
  · exact (by decide : ∀ n : K, n+n=1 → n= -1 ∧ n= -1) _ a
  rw [coeff_neg,neg_add_cancel] at a
  exact False.elim (zero_ne_one a)

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

lemma eighth_agree {P A : K[X]} (du : Duo 3 2 0 u P A)
    (g : Gr 1 0 (-5) u U) : U.coeff 8 = A.coeff 8 := by
  apply Slot.unique (by decide) (g 8)
  rw [show (-5:ℤ) - 0*↑(8:ℕ)=1*(-5) by decide]
  apply Slot.change_scale (by decide : (0:ℤ)<3) (by decide)
  convert du.second 8 (by decide) using 1
  norm_num

lemma Normal.result {t : K} (h : Normal s u v w b p t)
    (hu : Gr 1 0 (-5) u U) (hv : Gr 1 0 (-5) v V) (hw : Gr 1 0 (-5) w W) :
    U.coeff 8= -1 ∧ V.coeff 8= -1 ∧ W=0 := by
  have he : (0:ℤ)<3 := by decide
  obtain ⟨A,da⟩ := h.gu.next he
  obtain ⟨B,db⟩ := h.gv.next he
  obtain ⟨D,dd⟩ := h.gw.next he
  obtain ⟨x,z⟩ := Normal.eighth h da db dd
  rw [← eighth_agree da hu,← eighth_agree db hv] at x
  rw [← eighth_agree dd hw] at z
  have m := h.fields
  have a := peak_of m.wu hu h.gu
  have d := peak_of m.wv hv h.gv
  have f := peak_of m.ww hw h.gw
  have g : U.coeff 8= -1 ∧ V.coeff 8= -1 := by
    by_cases n : U.coeff 8 = 0
    · have nv : V.coeff 8 ≠ 0 := by intro v; rw [n,v,add_zero] at x; exact zero_ne_one x
      have ne : V ≠ 0 := by intro e; rw [e,coeff_zero] at nv; exact nv rfl
      rcases m.swap.partner hv hu hw d a f ne with r|r
      · exact False.elim (nv (r.zero n))
      exact False.elim (nv (r.zero z))
    have ne : U ≠ 0 := by intro e; rw [e,coeff_zero] at n; exact n rfl
    rcases m.partner hu hv hw a d f ne with r|r
    · exact r.minus x
    exact False.elim (n (r.zero z))
  refine ⟨g.1,g.2,?_⟩
  rcases m.top hu hv hw with e|e|e
  · have a := g.1
    rw [e,coeff_zero] at a
    exact False.elim ((by decide : (0:K) ≠ -1) a)
  · have a := g.2
    rw [e,coeff_zero] at a
    exact False.elim ((by decide : (0:K) ≠ -1) a)
  exact e

end

/-! ## Initial forms at weight 1/2 -/

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {t : K}

noncomputable def majorU : K[X] := X^6-X^8

lemma strong_sign {A : K[X]} (g : Gr 3 2 0 u (two_terms t 1))
    (h : Gr 1 0 (-5) u A) (z : A.coeff 8 = -1) :
    Gr 2 1 (-2) u majorU := by
  intro i
  by_cases a : i=6
  · subst i
    have q := g 6
    rw [show (0:ℤ)-2*↑(6:ℕ)=3*(-4) by decide] at q
    norm_num only [two_terms,coeff_add,coeff_C_mul,coeff_X_pow,if_true,if_false,
      mul_one,mul_zero,zero_add] at q
    rw [show (-2:ℤ)-1*↑(6:ℕ)=2*(-4) by decide]
    norm_num only [majorU,coeff_sub,coeff_X_pow,if_true,if_false,sub_zero]
    rw [show (-8:ℤ) = 2*(-4) by decide]
    apply Slot.change_scale (by decide : (0:ℤ)<3) (by decide)
    convert q using 1
    norm_num
  by_cases b : i=8
  · subst i
    have q := h 8
    rw [z,zero_mul,sub_zero] at q
    rw [show (-2:ℤ)-1*↑(8:ℕ)=2*(-5) by decide]
    norm_num only [majorU,coeff_sub,coeff_X_pow,if_true,if_false,zero_sub]
    exact Slot.change_scale (m:=2) (k:=-5) (by decide : (0:ℤ)<1) (by decide) (by simpa using q)
  rw [majorU,coeff_sub,coeff_X_pow,coeff_X_pow,if_neg a,if_neg b,sub_zero]
  by_cases ns : u.coeff i=0
  · rw [ns]; exact Slot.zero (by decide) _
  have p1 := g.coeff_value (by decide) i ns
  have p2 := h.coeff_value (by decide) i ns
  apply Slot.strict ns
  omega

lemma light_sign (g : Gr 3 2 0 w (two_terms t 0)) (h : Low 1 0 (-4) w) :
    Low 2 1 (-1) w := by
  refine Gr.obtain (by decide) _ ?_
  intro i hi
  have f := h.coeff _ hi
  have g1 := g.coeff_value (by decide) i hi
  by_cases hh : i=6
  · have a := g.strict_coeff (by decide) i hi (by norm_num [hh,two_terms,coeff_X_pow])
    omega
  omega

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {t : K}

lemma trace_half (g : Gr 3 2 1 (gap s) (C t*X^5)) (hs : Low 1 0 (-4) s)
    (ru : residue (s.coeff 0) 1) :
    ∃ d : K, Gr 2 1 (-1) s (C t*X^5 + C d*X^7) := by
  obtain ⟨R,a⟩ := Gr.obtain (m:=1) (k:=-1) (by decide : (0:ℤ)<2) (gap s)
    (fun i hi => by
      have d := hs.gap _ hi
      have q := g.coeff_value (by decide) _ hi
      omega)
  have x : R.coeff 5 = t := by
    have r := g 5
    rw [coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one] at r
    apply Slot.unique (by decide) (a 5)
    rw [show (-1:ℤ)-1*↑(5:ℕ) = 2*(-3) by decide]
    apply Slot.change_scale (by decide : (0:ℤ)<3) (by decide)
    convert r using 1
    norm_num
  have e : R=C t*X^5 + C (R.coeff 7)*X^7 := by
    ext i
    rw [coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow]
    split_ifs <;> try omega
    all_goals try (subst i; simp only [x,zero_add,add_zero,mul_one,mul_zero])
    rw [mul_zero,mul_zero,add_zero]
    by_contra n
    obtain ⟨y,r⟩ := a.exact_value (by decide) i n
    have q := g.coeff_value (by decide) _ y
    have d := hs.gap _ y
    omega
  rw [e] at a
  have q := ((Gr.trace_const (by decide : (0:ℤ)<2) 1 ru).lower (show (-1:ℤ)<0 by decide)).add a (by decide)
  rw [gap_restore,zero_add] at q
  exact ⟨_,q⟩

lemma Normal.half_shapes (h : Normal s u v w b p t) :
    ∃ d W, Gr 2 1 (-1) s (C t*X^5 + C d*X^7) ∧
      Gr 2 1 (-2) u majorU ∧ Gr 2 1 (-2) v majorU ∧ Gr 2 1 (-1) w W := by
  obtain ⟨U,gu⟩ := h.fields.hu
  obtain ⟨V,gv⟩ := h.fields.hv
  obtain ⟨Z,gw⟩ := h.fields.hw
  obtain ⟨au,av,n⟩ := Normal.result h gu gv gw
  rw [n] at gw
  obtain ⟨W,g⟩ := light_sign h.gw (gw.raise (by decide))
  obtain ⟨d,a⟩ := trace_half h.gs h.fields.jet.2 h.fields.cen.1.1
  exact ⟨d,W,a,strong_sign h.gu gu au,strong_sign h.gv gv av,g⟩

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

lemma Center.balanced (cen : Center s u v w b p) (gs : Gr 2 1 (-1) s S)
    (gu : Gr 2 1 (-2) u U) (gv : Gr 2 1 (-2) v V) (gw : Gr 2 1 (-1) w W) :
    S^3 + (S*(U^2+V^2) + 2*U*V*W) = 0 := by
  have he : (0:ℤ)<2 := by decide
  have d := (Gr.trace_const he 1 cen.1.1).cube he
  have g := d.add ((motion_half b p).lower (by decide)) he
  rw [← cen.2.2,tern_identity] at g
  have t := ((gu.sq he).add (gv.sq he) he).add ((gw.sq he).lower (by decide)) he
  have r := (gs.mul t he).add (Gr.triple he gu gv gw) he
  have z := (gs.cube he).add ((Gr.three he 1).mul r he) he
  rw [← tern,add_zero,one_mul] at z
  exact z.unique (g.lower (by decide)) he

noncomputable def halfS (t : K) : K[X] := C t*X^5*(1-X^2)
noncomputable def halfW (t : K) : K[X] := C t*X^3*(1-X^2)^2

lemma major_ne : majorU ≠ 0 := by
  intro h
  have z := congrArg (fun P : K[X] => P.coeff 6) h
  norm_num [majorU,coeff_X_pow] at z

lemma shape_eval {t d : K}
    (eq : S=C t*X^5+C d*X^7)
    (f : S^3 + (S*(majorU^2+majorU^2)+2*majorU*majorU*W)=0) :
    S=halfS t ∧ W=halfW t := by
  have n : majorU.eval 1 = 0 := by simp [majorU]
  have x := congrArg (eval 1) f
  simp only [eval_add,eval_mul,eval_zero,eval_pow,n,zero_pow (by decide : (2:ℕ)≠0),
    mul_zero,zero_mul,add_zero] at x
  have e : S.eval 1 = 0 := by by_contra nz; exact (pow_ne_zero 3 nz) x
  rw [eq] at e
  simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X,one_pow,mul_one] at e
  have se : S=halfS t := by
    rw [eq,eq_neg_of_add_eq_zero_right e,map_neg,halfS]
    ring
  refine ⟨se,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero gr_two major_ne) major_ne)
  have a : S^3+(S*(majorU^2+majorU^2)+2*majorU*majorU*halfW t)=0 := by
    rw [se,halfS,halfW,majorU]
    have r : (C t)^3 = C t := by rw [← map_pow,field_cube]
    linear_combination X^15*(1-X^2)^3*r + C t*X^15*(1-X^2)^3*residue_three_poly
  exact add_left_cancel (add_left_cancel (f.trans a.symm))

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {t : K}

structure Tangent (d : ℕ) (s : ℚ[X]) (t : K) : Prop where
  data : ∃ S, Gr 2 1 (-d) s S ∧ S.eval 1=0 ∧ (derivative S).eval 1=t

lemma Normal.tangents (n : Normal s u v w b p t) :
    Tangent 1 s t ∧ Tangent 2 u 1 ∧ Tangent 2 v 1 ∧ Tangent 1 w 0 := by
  obtain ⟨d,W,gs,gu,gv,gw⟩ := Normal.half_shapes n
  obtain ⟨es,ew⟩ := shape_eval rfl (n.fields.cen.balanced gs gu gv gw)
  rw [es] at gs
  rw [ew] at gw
  have z : majorU.eval 1 = 0 := by simp [majorU]
  have d : (derivative majorU).eval 1 = 1 := by
    simp [majorU,derivative_pow]
    decide
  refine ⟨⟨_,gs,?_,?_⟩,⟨_,gu,z,d⟩,⟨_,gv,z,d⟩,⟨_,gw,?_,?_⟩⟩
  · simp [halfS]
  · simp [halfS,derivative_mul,derivative_pow]
    simpa only [mul_neg] using (by decide : ∀ t : K, t * -2=t) t
  · simp [halfW]
  · simp [halfW,derivative_mul,derivative_pow]

end

/-! ## Exact calculations in the quadratic algebra -/

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

/-- The ring obtained by adjoining a symbol with square 3. -/
abbrev Ext := QuadraticAlgebra ℚ 3 0
noncomputable def rho : Ext := QuadraticAlgebra.omega

lemma rho_sq : rho^2 = 3 := by
  rw [rho,pow_two,QuadraticAlgebra.omega_mul_omega_eq_mk]
  rfl

variable {x y : Ext} {r t c d : K}

lemma rho_cancel (h : rho*x=rho*y) : x=y := by
  have e := congrArg QuadraticAlgebra.re h
  have f := congrArg QuadraticAlgebra.im h
  simp only [rho,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.omega_re,
    QuadraticAlgebra.omega_im,zero_mul,one_mul,mul_one,zero_add,add_zero] at e f
  exact QuadraticAlgebra.ext f (mul_left_cancel₀ (by norm_num : (3:ℚ)≠0) e)

lemma three_cancel (h : 3*x=3*y) : x=y := by
  rw [← rho_sq,pow_two,mul_assoc,mul_assoc] at h
  exact rho_cancel (rho_cancel h)

def Digits (x : Ext) (r t : K) := residue x.re r ∧ residue x.im t

lemma Digits.add (a : Digits x r t) (b : Digits y c d) :
    Digits (x+y) (r+c) (t+d) := ⟨res_add a.1 b.1,res_add a.2 b.2⟩

lemma Digits.mul (a : Digits x r t) (b : Digits y c d) :
    Digits (x*y) (r*c) (r*d+t*c) := by
  constructor
  · rw [QuadraticAlgebra.re_mul]
    have g : residue 3 0 := by simpa [show (3:K)=0 by decide] using res_ofInt 3
    simpa only [zero_mul,add_zero] using
      res_add (res_mul a.1 b.1) (res_mul (res_mul g a.2) b.2)
  rw [QuadraticAlgebra.im_mul,zero_mul,zero_mul,add_zero]
  exact res_add (res_mul a.1 b.2) (res_mul a.2 b.1)

lemma Digits.zero : Digits 0 0 0 := ⟨res_zero,res_zero⟩

lemma Digits.one : Digits 1 1 0 := ⟨by change residue (1:ℚ) 1; simpa using res_ofInt 1,res_zero⟩

lemma Digits.ofRat {a : ℚ} (h : residue a r) :
    Digits (algebraMap ℚ Ext a) r 0 := ⟨h,res_zero⟩

lemma Digits.ofRho : Digits rho 0 1 := ⟨res_zero,by change residue (1:ℚ) 1; simpa using res_ofInt 1⟩

lemma Digits.divide (a : Digits x 0 t) : ∃ y d, Digits y t d ∧ x=rho*y := by
  obtain ⟨d,n⟩ := residue.divide a.1
  refine ⟨⟨x.im,x.re/3⟩,d,⟨a.2,n⟩,?_⟩
  rw [rho,QuadraticAlgebra.omega_mul_mk]
  ext <;> simp
  ring

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {x y : Ext} {r t c d : K}

lemma Slot.rescaled {x : ℚ} {n : ℕ} (h : Slot 2 (-(↑(2*n:ℕ))) x r) :
    residue ((3:ℚ)^n*x) r := by
  obtain ⟨i,u,v,h,e,f,rfl⟩ := h
  obtain ⟨y,z,m,g,hz⟩ := Slot.align (i:=-(n:ℤ)) (k:=-(↑(2*n:ℕ))) (by decide : (0:ℤ)<2)
    (show -(n:ℤ) ≤ i by omega) e (by omega)
  rw [f,g,hz,if_pos (by omega),zpow_neg,zpow_natCast,← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul]
  exact m

lemma Twin.digits {x : ℚ} {n : ℕ} (h : Twin 2 (-(n:ℤ)) x r t) :
    Digits (algebraMap ℚ Ext x * rho^n) r t := by
  have e (j : ℕ) : rho^(2*j) = algebraMap ℚ Ext ((3:ℚ)^j) := by
    rw [pow_mul,rho_sq,map_pow,map_ofNat]
  rcases Nat.even_or_odd n with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [← two_mul] at h ⊢
    have z := h.2.1 (by omega)
    rw [z,e,mul_comm,← map_mul]
    exact Digits.ofRat h.1.rescaled
  have nd : ¬ (2:ℤ) ∣ -(↑(2*j+1:ℕ)) := by omega
  have g := h.2.2 nd
  rw [show -(↑(2*j+1:ℕ):ℤ)+1=-(↑(2*j:ℕ)) by omega] at g
  rw [h.1.no_weight nd,pow_succ,e,← mul_assoc,mul_comm (algebraMap ℚ Ext x),
      ← map_mul]
  simpa only [mul_zero,mul_one,add_zero] using (Digits.ofRat g.rescaled).mul Digits.ofRho

noncomputable def nearOne (z : ℤ) : Ext := 1+rho*algebraMap ℚ Ext (z:ℚ)

lemma nearOne_power (z : ℤ) (i : ℕ) : Digits ((nearOne z)^i) 1 (i*(z:K)) := by
  have g : Digits (nearOne z) 1 (z:K) := by
    simpa only [nearOne,zero_mul,one_mul,add_zero,zero_add] using
      Digits.one.add (Digits.ofRho.mul (Digits.ofRat (res_ofInt z)))
  induction i with
  | zero => simpa using Digits.one
  | succ i ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,add_comm]
    simpa only [one_mul,mul_one] using ih.mul g

lemma Digits.sum {α : Type} (F : Finset α) (f : α → Ext) (r t : α → K)
    (h : ∀ i ∈ F, Digits (f i) (r i) (t i)) :
    Digits (∑ i ∈ F, f i) (∑ i ∈ F, r i) (∑ i ∈ F, t i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using Digits.zero
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {r t : K} {N : ℕ}

noncomputable def sample (z : ℤ) : ℚ[X] →+* Ext :=
  eval₂RingHom (algebraMap ℚ Ext) (rho*nearOne z)

lemma sample_X (z : ℤ) : sample z X = rho*nearOne z := by simp [sample]

lemma sample_C (z : ℤ) (x : ℚ) : sample z (C x) = algebraMap ℚ Ext x := by
  simp [sample]

lemma sample_sum (z : ℤ) (d : ℕ) (h : s.natDegree < N) :
    rho^d * sample z s = ∑ i ∈ Finset.range N,
      algebraMap ℚ Ext (s.coeff i) * rho^(d+i) * nearOne z^i := by
  conv_lhs => rw [s.as_sum_range_C_mul_X_pow' h]
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,sample_C,map_pow,sample_X,pow_add,mul_pow]
  ring

lemma read_one (h : S.natDegree < N) :
    S.eval 1 = ∑ i ∈ Finset.range N, S.coeff i := by
  conv_lhs => rw [S.as_sum_range_C_mul_X_pow' h]
  simp [eval_finsetSum]

lemma read_slope (h : S.natDegree < N) :
    (derivative S).eval 1 = ∑ i ∈ Finset.range N, S.coeff i*i := by
  conv_lhs => rw [S.as_sum_range_C_mul_X_pow' h]
  rw [map_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul_X_pow,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]

lemma Duo.read {T : K[X]} {d : ℕ} (f : Duo 2 1 (-d) s S T) (z : ℤ) :
    Digits (rho^d * sample z s) (S.eval 1) ((derivative S).eval 1 * (z:K) + T.eval 1) := by
  let N := max (max S.natDegree T.natDegree) s.natDegree + 1
  have hs : s.natDegree < N := by unfold N; omega
  have h : S.natDegree < N := by unfold N; omega
  have g : T.natDegree < N := by unfold N; omega
  rw [sample_sum z d hs,read_one h,read_slope h,read_one g,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Digits.sum
  intro i _
  have c := f i
  rw [show -(d:ℤ)-1*i = -((d+i:ℕ):ℤ) by omega] at c
  simpa only [mul_one,mul_assoc] using c.digits.mul (nearOne_power z i)

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {x y : Ext} {r t c d : K}

def Value (x : Ext) (r : K) := ∃ t, Digits x r t

lemma Value.int (n : ℤ) : Value (algebraMap ℚ Ext (n:ℚ)) (n:K) :=
  ⟨_,Digits.ofRat (res_ofInt n)⟩

lemma Value.pi : Value rho 0 := ⟨_,Digits.ofRho⟩

lemma Value.one : Value 1 1 := ⟨_,Digits.one⟩

lemma Value.two : Value 2 2 := by simpa only [Int.cast_ofNat,map_ofNat] using Value.int 2

lemma Value.three : Value 3 0 := by simpa only [Int.cast_ofNat,map_ofNat,show (3:K)=0 by decide] using Value.int 3

lemma Value.add (h : Value x r) (g : Value y t) : Value (x+y) (r+t) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,g⟩ := g
  exact ⟨_,h.add g⟩

lemma Value.neg (h : Value x r) : Value (-x) (-r) := by
  obtain ⟨a,h⟩ := h
  exact ⟨-a,res_neg h.1,res_neg h.2⟩

lemma Value.mul (h : Value x r) (g : Value y t) : Value (x*y) (r*t) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,g⟩ := g
  exact ⟨_,h.mul g⟩

lemma Value.pow (h : Value x r) (n : ℕ) : Value (x^n) (r^n) := by
  induction n with
  | zero => simpa using Value.one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma Value.unique (h : Value x r) (g : Value x t) : r=t := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,g⟩ := g
  exact res_unique h.1 g.1

lemma Value.div (h : Value (rho*x) 0) : ∃ t, Value x t := by
  obtain ⟨t,h⟩ := h
  obtain ⟨a,b,g,k⟩ := h.divide
  rw [rho_cancel k]
  exact ⟨_,_,g⟩

lemma Value.unit_cube (h : Value x 1) : ∃ y, Value y 0 ∧ x^3=1+3*y := by
  have r := h.add Value.one.neg
  rw [add_neg_cancel] at r
  obtain ⟨_,m⟩ := r
  obtain ⟨z,l,g,e⟩ := m.divide
  have q : Value z _ := ⟨_,g⟩
  have a : x=1+rho*z := by linear_combination e
  have y := ((Value.pi.mul q).add (Value.three.mul (q.pow 2))).add
    (Value.pi.mul (q.pow 3))
  simp only [zero_mul,add_zero] at y
  refine ⟨_,y,?_⟩
  rw [a]
  linear_combination (3*z^2+rho*z^3)*rho_sq

lemma Tangent.sample_value {d : ℕ} (h : Tangent (d+1) s t) :
    ∃ a : K, ∀ z : ℤ, Value (rho^d * sample z s) (t*(z:K)+a) := by
  obtain ⟨S,g,b,c⟩ := h.data
  obtain ⟨R,r⟩ := g.next (by decide)
  refine ⟨R.eval 1,?_⟩
  intro z
  have v := Duo.read (d:=d+1) r z
  rw [b,c,pow_succ',mul_assoc] at v
  obtain ⟨_,_,m,e⟩ := v.divide
  rw [rho_cancel e]
  exact ⟨_,m⟩

end

/-! ## The three evaluations at the singular point -/

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

lemma LocalCase.at_point (h : LocalCase s u v w b p) (z : ℤ) :
    ∃ y, Value y 0 ∧ (sample z s)^3+
      3*sample z s*((sample z u)^2+(sample z v)^2+(sample z w)^2)+
      6*sample z u*sample z v*sample z w=1+3*y := by
  obtain ⟨a,e⟩ := h.affine
  have n : Value (nearOne z) 1 := by
    have q := nearOne_power z 1
    rw [pow_one] at q
    exact ⟨_,q⟩
  have q := (Value.three.mul (Value.int a)).add ((Value.int p).mul (Value.pi.mul n))
  simp only [zero_mul,mul_zero,add_zero] at q
  refine ⟨_,q,?_⟩
  have f := congrArg (sample z) e
  simp only [form,map_add,map_pow,map_mul,map_ofNat,sample_X,sample_C,map_one] at f
  rw [f]
  ring

section
variable {s u v w y : Ext} {a b c d : K}

lemma at_residue (ps : Value s a) (pu : Value (rho*u) b)
    (pv : Value (rho*v) c) (pw : Value w d)
    (py : Value y 0) (eq : s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w=1+3*y) :
    a^3+a*(b^2+c^2)+2*b*c*d=1 := by
  have f := ((ps.pow 3).add (ps.mul (((pu.pow 2).add (pv.pow 2)).add
    (Value.three.mul (pw.pow 2))))).add (((Value.two.mul pu).mul pv).mul pw)
  have e : s^3+s*((rho*u)^2+(rho*v)^2+3*w^2)+2*(rho*u)*(rho*v)*w=1+3*y := by
    linear_combination eq + (s*(u^2+v^2)+2*u*v*w)*rho_sq
  rw [e] at f
  simpa only [zero_mul,add_zero] using f.unique (Value.one.add (Value.three.mul py))

lemma unit_reject (ps : Value s 1) (pu : Value (rho*u) 0)
    (pv : Value (rho*v) 0) (pw : Value w (-1))
    (py : Value y 0) (eq : s^3 + 3*s*(u^2+v^2+w^2) + 6*u*v*w=1+3*y) : False := by
  obtain ⟨T,pT,ec⟩ := ps.unit_cube
  obtain ⟨x,hu⟩ := pu.div
  obtain ⟨z,hv⟩ := pv.div
  have e : T+s*(u^2+v^2+w^2)+2*u*v*w=y := by
    apply three_cancel
    linear_combination eq - ec
  have r := (pT.add (ps.mul (((hu.pow 2).add (hv.pow 2)).add (pw.pow 2)))).add
    (((Value.two.mul hu).mul hv).mul pw)
  rw [e] at r
  exact (by decide : ∀ x z : K, 0 + 1*(x^2+z^2+(-1)^2)+2*x*z*(-1)≠0) x z (r.unique py)

end

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

/- Three residue substitutions suffice, including at the singular point. -/
set_option maxHeartbeats 900000 in
lemma three_samples :
    ∀ t A B D R : K, t ≠ 0 →
    (∀ z : K, (t*z+A)^3+(t*z+A)*((z+B)^2+(z+D)^2)+2*(z+B)*(z+D)*R=1) →
    t*(-B)+A=1 ∧ -B+D=0 ∧ R= -1 := by decide

theorem Normal.impossible {t : K} (h : Normal s u v w b p t) : False := by
  obtain ⟨ts,tu,tv,tw⟩ := Normal.tangents h
  obtain ⟨A,sa⟩ := Tangent.sample_value (d:=0) ts
  obtain ⟨B,ub⟩ := Tangent.sample_value (d:=1) tu
  obtain ⟨D,vd⟩ := Tangent.sample_value (d:=1) tv
  obtain ⟨R,wr⟩ := Tangent.sample_value (d:=0) tw
  simp only [pow_zero,pow_one,one_mul,zero_mul,zero_add] at sa ub vd wr
  have ev (z : K) : (t*z+A)^3+(t*z+A)*((z+B)^2+(z+D)^2)+2*(z+B)*(z+D)*R=1 := by
    obtain ⟨n,rfl⟩ := eval_surjective z
    obtain ⟨_,y,e⟩ := h.fields.at_point n
    exact at_residue (sa n) (ub n) (vd n) (wr n) y e
  obtain ⟨ss,vv,ww⟩ := three_samples t A B D R h.nt ev
  obtain ⟨n,en⟩ := eval_surjective (-B)
  obtain ⟨_,y,e⟩ := h.fields.at_point n
  have gs := sa n
  have gu := ub n
  have gv := vd n
  have gw := wr n
  rw [en,ss] at gs
  rw [en,neg_add_cancel] at gu
  rw [en,vv] at gv
  rw [ww] at gw
  exact unit_reject gs gu gv gw y e

theorem LocalCase.impossible (h : LocalCase s u v w b p) : False := by
  obtain ⟨_,_,_,_,e⟩ := h.normalize
  exact Normal.impossible e

end

/-! ## The two special residue classes -/

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

noncomputable def disc (z : ℤ) := (X+C (z:ℚ)).comp (3*X)

lemma disc_int (z : ℤ) : intVal (disc z) :=
  (intVal.shift z).compose intVal.triple

lemma LocalCase.of_window (cen : Center s u v w b p)
    (f : ∃ a : ℤ, form s u v w = C ((1+9*a):ℚ)+C ((3*p):ℚ)*X) (iv : intVal s)
    (wu : Window 22 u) (wv : Window 22 v) (ww : Window 22 w) :
    LocalCase s u v w b p := by
  obtain ⟨hu,hv,hw⟩ := at_most_five (by decide) cen wu wv ww
  obtain ⟨_,q⟩ := cen.no_child_pole wu.1 wv.1 ww.1 (wu.child (by decide))
    (wv.child (by decide)) (ww.child (by decide))
  have t := trace_low (cen.base 0 (by decide)) (by decide : (-5:ℤ)<0) hu hv hw
  exact ⟨cen,f,iv,wu,wv,ww,hu,hv,hw,central_jet cen q,t⟩

structure Affine (s u v w : ℚ[X]) (p q : ℤ) : Prop where
  sv : intVal s
  uv : intVal u
  vv : intVal v
  wv : intVal w
  hp : ¬ (3:ℤ) ∣ p
  eq : form s u v w = C (p:ℚ)*X+C (q:ℚ)

variable {q : ℤ}

lemma Affine.reflect (a : Affine s u v w p q) : Affine (-s) (-u) (-v) (-w) (-p) (-q) := by
  refine ⟨a.sv.neg,a.uv.neg,a.vv.neg,a.wv.neg,by simpa using a.hp,?_⟩
  rw [Int.cast_neg,Int.cast_neg,map_neg,map_neg,
    show form (-s) (-u) (-v) (-w) = -(form s u v w) by unfold form; ring,a.eq]
  ring

lemma Low.window {d : ℕ} (g : Low 1 0 (-d) u) (i : intVal u) (z : ℤ) :
    Window d (u.comp (disc z)) :=
  ⟨i.compose (disc_int z),_,g.shift z,(comp_assoc _ _ _).symm⟩

lemma Affine.chart (a : Affine s u v w p q) :
    ∃ z b r : ℤ, (p:K)*z+q=1 ∧
    Center (s.comp (disc z)) (u.comp (disc z)) (v.comp (disc z)) (w.comp (disc z)) b p ∧
    form (s.comp (disc z)) (u.comp (disc z)) (v.comp (disc z)) (w.comp (disc z)) =
      C ((1+9*r):ℚ)+C ((3*p):ℚ)*X := by
  have h0 : (p:K) ≠ 0 := fun e => a.hp (cast_dvd_three e)
  obtain ⟨z,hz⟩ := offset p q a.hp
  let r := (p*z+q)/9
  have m : p*z+q = 1+9*r := by dsimp only [r]; omega
  have ev : form (s.comp (disc z)) (u.comp (disc z)) (v.comp (disc z)) (w.comp (disc z)) =
      C ((1+9*r):ℚ)+C ((3*p):ℚ)*X := by
    have h := congrArg (Int.cast (R:=ℚ)) m
    push_cast at h
    rw [form_comp,a.eq,add_comp,mul_comp,C_comp,X_comp,C_comp,← h]
    unfold disc
    rw [add_comp,X_comp,C_comp]
    simp only [map_mul,map_add,C_ofNat]
    ring
  have iv := disc_int z
  obtain ⟨b,cen⟩ := prepare_center (a.sv.compose iv) (a.uv.compose iv) (a.vv.compose iv)
    (a.wv.compose iv) p r h0 ev
  refine ⟨z,b,r,?_,cen,ev⟩
  rw [← Int.cast_mul,← Int.cast_add,m,Int.cast_add,Int.cast_one,Int.cast_mul,
    Int.cast_ofNat,show (9:K)=0 by decide,zero_mul,add_zero]

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {q x y z : ℤ}

lemma Affine.cannot_fit (a : Affine s u v w p q)
    (hu : Low 1 0 (-22) u) (hv : Low 1 0 (-22) v) (hw : Low 1 0 (-22) w) : False := by
  obtain ⟨z,b,r,_,g,f⟩ := a.chart
  exact (LocalCase.of_window g ⟨r,f⟩ (a.sv.compose (disc_int z))
    (hu.window (d:=22) a.uv z) (hv.window (d:=22) a.vv z) (hw.window (d:=22) a.wv z)).impossible

def ShortAt (z : ℤ) (u : ℚ[X]) := Low 1 0 (-5) (u.comp (disc z))

lemma ShortAt.unneg (h : ShortAt x (-u)) : ShortAt x u := by
  unfold ShortAt at *
  rw [neg_comp] at h
  simpa only [neg_neg] using h.neg

lemma Affine.good_class (a : Affine s u v w p q)
    (hu : Low 1 0 (-23) u) (hv : Low 1 0 (-23) v) (hw : Low 1 0 (-23) w) :
    ∃ z : ℤ, (p:K)*z+q=1 ∧ ShortAt z u ∧ ShortAt z v ∧ ShortAt z w := by
  obtain ⟨z,_,_,x,g,_⟩ := a.chart
  exact ⟨z,x,at_most_five (by decide) g (hu.window (d:=23) a.uv z)
    (hv.window (d:=23) a.vv z) (hw.window (d:=23) a.wv z)⟩

lemma ShortAt.order (h : ShortAt x u) (g : Gr 1 0 (-23) u U) :
    X^18 ∣ move U x := by
  obtain ⟨D,d⟩ := h
  rw [disc,← comp_assoc] at d
  exact (g.shift x).order (Gr.scale_iff.mpr d) (by decide)

lemma distinct_three (n : U≠0) (xy : (x:K)≠y) (xz : (x:K)≠z) (yz : (y:K)≠z)
    (hx : X^18 ∣ move U x) (hy : X^18 ∣ move U y) (hz : X^17 ∣ move U z) :
    53 ≤ U.natDegree := by
  have ab := (linear_coprime xy).pow.mul_dvd (restore_shift hx) (restore_shift hy)
  have abc := ((linear_coprime xz).pow.mul_left (linear_coprime yz).pow).mul_dvd ab (restore_shift hz)
  have le := natDegree_le_of_dvd abc n
  have nz (a : K) (i : ℕ) := pow_ne_zero i (X_sub_C_ne_zero a)
  rw [natDegree_mul (mul_ne_zero (nz _ _) (nz _ _)) (nz _ _),
    natDegree_mul (nz _ _) (nz _ _)] at le
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using le

lemma fact17 : padicValNat 3 (17:ℕ).factorial ≤ 6 := by
  by_contra! h
  have hz := (padicValNat_dvd_iff_le (p:=3) (n:=7) (Nat.factorial_ne_zero 17)).mpr h
  exact (by decide : ¬ (3:ℕ)^7 ∣ (17:ℕ).factorial) hz

end

/-! ## The signed direction with a large coefficient -/

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

variable {x y z : ℤ}

def High (u : ℚ[X]) : Prop :=
  ∃ i : ℕ, 53 ≤ i ∧ (3:ℕ)^23 ∣ (u.coeff i).den ∧
    ∀ j : ℕ, padicValRat 3 (u.coeff i) ≤ padicValRat 3 (u.coeff j)

lemma high_of (g : Gr 1 0 k u U) (h : k ≤ -23) (n : U≠0)
    (d : 53 ≤ U.natDegree) : High u := by
  obtain ⟨_,e⟩ := g.exact_value (by decide) U.natDegree
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr n)
  simp only [zero_mul,sub_zero,one_mul] at e
  refine ⟨U.natDegree,d,?_,?_⟩
  · rw [padicValRat_def] at e
    exact (padicValNat_dvd_iff_le (u.coeff U.natDegree).den_ne_zero).mpr (by omega)
  intro j
  rw [← e]
  by_cases hz : u.coeff j = 0
  · rw [hz,padicValRat.zero]
    omega
  simpa using g.coeff_value (by decide) j hz

lemma cap23 (iv : intVal u) (no : ¬ High u) : Low 1 0 (-23) u := by
  obtain ⟨h,t⟩ := has_tops (show (0:ℤ)<1 by decide) 0
  obtain ⟨_,U,g,m⟩ := t u
  refine Low.mono ⟨_,g⟩ ?_
  by_contra! hn
  have n := m (by omega)
  have d := iv.order g 17 6 fact17 (by omega)
  have f (z : ℤ) := (iv.compose (intVal.shift z)).order (g.shift z) 17 6 fact17 (by omega)
  obtain ⟨_,ny,xy⟩ := unit_mod 1 (by decide)
  have le := three_roots n (by decide : ((1:ℤ):K) ≠ 0) ny xy d (f 1) (f (-1))
  exact no (high_of g (by omega) n (by omega))

lemma cap22 (iv : intVal u) (no : ¬ High u)
    (xy : (x:K)≠y) (xz : (x:K)≠z) (yz : (y:K)≠z)
    (a : ShortAt x u) (b : ShortAt y u) : Low 1 0 (-22) u := by
  obtain ⟨U,g⟩ := cap23 iv no
  suffices U=0 by rw [this] at g; exact g.raise (by decide)
  by_contra n
  have c := (iv.compose (intVal.shift z)).order (g.shift z) 16 6 fact16 (by decide)
  exact no (high_of g (by decide) n (distinct_three n xy xz yz (a.order g) (b.order g) c))

lemma Affine.high {q : ℤ} (a : Affine s u v w p q) :
    High u ∨ High v ∨ High w := by
  by_contra! no
  obtain ⟨nu,nv,nw⟩ := no
  have gu := cap23 a.uv nu
  have gv := cap23 a.vv nv
  have gw := cap23 a.wv nw
  obtain ⟨x,ex,ux,vx,wx⟩ := a.good_class gu gv gw
  obtain ⟨y,ey,uy,vy,wy⟩ := a.reflect.good_class gu.neg gv.neg gw.neg
  let z := -(p*q)
  have hp : (p:K) ≠ 0 := fun e => a.hp (cast_dvd_three e)
  have ez : (p:K)*z+q=0 := by
    unfold z
    rw [Int.cast_neg,Int.cast_mul,mul_neg,← mul_assoc,field_square hp,one_mul,neg_add_cancel]
  rw [Int.cast_neg,Int.cast_neg,neg_mul,← neg_add] at ey
  have exy : (x:K)≠y := by
    intro e
    rw [← e,ex] at ey
    exact (by decide : (-1:K)≠1) ey
  have exz : (x:K)≠z := by
    intro e
    rw [e,ez] at ex
    exact zero_ne_one ex
  have eyz : (y:K)≠z := by
    intro e
    rw [e,ez,neg_zero] at ey
    exact zero_ne_one ey
  exact a.cannot_fit (cap22 a.uv nu exy exz eyz ux uy.unneg)
    (cap22 a.vv nv exy exz eyz vx vy.unneg) (cap22 a.wv nw exy exz eyz wx wy.unneg)

end

section
variable {e m k j : ℤ} {s u v w l : ℚ[X]} {S U V W L : K[X]}
  {a b p : ℤ}

theorem signed_extreme (α : Fin 4 → ℚ[X]) (P Q : ℤ)
    (iv : ∀ i : Fin 4, ∀ z : ℤ, ∃ v : ℤ, (α i).eval (z:ℚ) = (v:ℚ))
    (eq : ∑ i : Fin 4, (α i)^3 = C (P:ℚ) * X + C (Q:ℚ)) (hp : ¬ (3:ℤ) ∣ P) :
    let u := α 0 + α 1 - α 2 - α 3
    let v := α 0 - α 1 + α 2 - α 3
    let w := α 0 - α 1 - α 2 + α 3
    High u ∨ High v ∨ High w := by
  have a : intVal (α 0) := iv 0
  have b : intVal (α 1) := iv 1
  have c : intVal (α 2) := iv 2
  have d : intVal (α 3) := iv 3
  have np : ¬ (3:ℤ) ∣ 16*P := by
    intro e
    exact hp ((Int.prime_three.dvd_mul.mp e).resolve_left (by decide))
  apply Affine.high (s:=α 0+α 1+α 2+α 3) (p:=16*P) (q:=16*Q)
  refine ⟨((a.add b).add c).add d,((a.add b).sub c).sub d,((a.sub b).add c).sub d,
    ((a.sub b).sub c).add d,np,?_⟩
  rw [Fin.sum_univ_four] at eq
  rw [hadamard,eq]
  push_cast
  simp only [map_mul,C_ofNat]
  ring

end

end SignedFourCubes

theorem OMA.solution : OMA.R_mo_446494_R1_H2_R1.H2 := by
  intro α P Q iv eq hp
  rcases SignedFourCubes.signed_extreme α P Q iv eq hp with h|h|h
  · obtain ⟨i,hi,dv,_⟩ := h
    exact ⟨i,hi,Or.inl dv⟩
  · obtain ⟨i,hi,dv,_⟩ := h
    exact ⟨i,hi,Or.inr (Or.inl dv)⟩
  obtain ⟨i,hi,dv,_⟩ := h
  exact ⟨i,hi,Or.inr (Or.inr dv)⟩
