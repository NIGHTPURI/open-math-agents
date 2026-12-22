import OMAStatements.S_oeis_a401737
import Mathlib

/-!
# Diagonal returns in the greedy square array

A reduction of OEIS A401737 (Alper Ferudun), formalized by @gaudinfrederic.
Proof of the reduction by @NIGHTPURI.
The two dyadic estimates remain open. The estimates count rows, without
counting multiple returns in a row more than once.

An unconditional bound, `sparse_misses`, applies even without the dyadic
restriction. For each K there is an exponent e such that if S is a set
of rows i < M each missing some color at most K in a common window of
M columns, then |S|^e * (3M) ≤ (3M)^e. The window can start anywhere.

The proof uses a Hilbert cube of positive (possibly repeated) weights.
One half of the directions indexes the rows of a triangular region.
Its shorter width also leaves room for the columns. Mathlib's Hales-Jewett
theorem gives a monochromatic square of positive side.

The diagonal witness observation also appears in #143738. For an earlier
use of Gallai-Witt on arithmetic progressions, see #314454. No periodicity
assumption, finite search or earlier reduction is used here.
-/

namespace OMA.R_oeis_a401737_R2
open OMA.S_oeis_a401737 Finset

section
/-- Count ordered pairs in S by their absolute difference. -/
lemma popular_gap {S : Finset ℕ} {N : ℕ} (hn : 0 < N) (hs : S ⊆ range N) :
    ∃ d : ℕ, 0 < d ∧ S.card ^ 2 ≤ 3*N*max 1 (S.filter fun x => x+d ∈ S).card := by
  obtain ⟨i, _, largest⟩ := exists_max_image (range N)
    (fun k => (S.filter fun x => x+(k+1) ∈ S).card) ⟨0,mem_range.mpr hn⟩
  let b := (S.filter fun x => x+(i+1) ∈ S).card
  let A (k : ℕ) : Finset (ℕ × ℕ) :=
    ((S.filter fun x => x+(k+1) ∈ S).image fun t => (t,t+(k+1))) ∪
    ((S.filter fun x => x+(k+1) ∈ S).image fun t => (t+(k+1),t))
  have each (k : ℕ) (hk : k ∈ range N) : (A k).card ≤ b + b := by
    have g : (S.filter fun x => x+(k+1) ∈ S).card ≤ b := largest _ hk
    exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans g) (card_image_le.trans g))
  have both (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (lt : x < y) :
      (x,y) ∈ (range N).biUnion A ∧ (y,x) ∈ (range N).biUnion A := by
    let k := y-x-1
    have h : y<N := mem_range.mp (hs hy)
    have hk : k ∈ range N := mem_range.mpr (by dsimp [k]; omega)
    have e : x+(k+1)=y := by dsimp [k]; omega
    have t : x ∈ (S.filter fun x => x+(k+1) ∈ S) := mem_filter.mpr ⟨hx, by rw [e]; exact hy⟩
    constructor
    · exact mem_biUnion.mpr ⟨k,hk,mem_union.mpr (Or.inl (mem_image.mpr ⟨x,t,by rw [e]⟩))⟩
    · exact mem_biUnion.mpr ⟨k,hk,mem_union.mpr (Or.inr (mem_image.mpr ⟨x,t,by rw [e]⟩))⟩
  have cover : S ×ˢ S ⊆ (S.image fun x => (x,x)) ∪ (range N).biUnion A := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    apply mem_union.mpr
    rcases lt_trichotomy x y with h|rfl|h
    · exact Or.inr (both x y hx hy h).1
    · exact Or.inl (mem_image.mpr ⟨x,hx,rfl⟩)
    · exact Or.inr (both y x hy hx h).2
  have c : ((range N).biUnion A).card ≤ N*(b+b) := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_card_nsmul (range N) (fun k => (A k).card) (b+b) each
  have sc : S.card ≤ N := by simpa using card_le_card hs
  refine ⟨i+1, by omega, ?_⟩
  calc
    S.card^2 = (S ×ˢ S).card := by rw [card_product, pow_two]
    _ ≤ N + N*(b+b) := (card_le_card cover).trans
      ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans sc) c))
    _ ≤ 3*N*max 1 b := by
      have g : 1+(b+b) ≤ 3*max 1 b := by omega
      calc
        _ = N*(1+(b+b)) := by ring
        _ ≤ N*(3*max 1 b) := Nat.mul_le_mul_left N g
        _ = _ := by ring

end

section
/-- Extend a Hilbert cube of positive weights by one extra direction. -/
lemma grow_cube {ι : Type} [DecidableEq ι] {I : Finset ι} {i : ι}
    {S : Finset ℕ} {d : ℕ} (hi : i ∉ I) (hd : 0 < d)
    (h : (∃ (a : ℕ) (w : ι → ℕ), (∀ i ∈ I, 0 < w i) ∧
      ∀ f : ι → Bool, a + ∑ i ∈ I, (if f i then w i else 0) ∈ (S.filter fun x => x+d ∈ S))) : (∃ (a : ℕ) (w : ι → ℕ), (∀ k ∈ (insert i I), 0 < w k) ∧
      ∀ f : ι → Bool, a + ∑ k ∈ (insert i I), (if f k then w k else 0) ∈ S) := by
  obtain ⟨a, w, pos, mem⟩ := h
  let u : ι → ℕ := fun t => if t=i then d else w t
  refine ⟨a, u, ?_, ?_⟩
  · intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · simpa [u] using hd
    · simpa [u, ne_of_mem_of_not_mem ht hi] using pos t ht
  intro f
  have q : (∑ t ∈ I, if f t then u t else 0) =
      ∑ t ∈ I, if f t then w t else 0 := by
    refine sum_congr rfl ?_
    intro t ht
    simp [u, ne_of_mem_of_not_mem ht hi]
  rw [sum_insert hi, q]
  obtain ⟨small,big⟩ := mem_filter.mp (mem f)
  cases hfi : f i
  · simpa using small
  · simpa [u, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using big


/-- An elementary quantitative Hilbert cube bound. -/
theorem cube_bound {ι : Type} (I : Finset ι) {N : ℕ} (hn : 0 < N)
    {S : Finset ℕ} (hs : S ⊆ range N) (no : ¬(∃ (a : ℕ) (w : ι → ℕ), (∀ i ∈ I, 0 < w i) ∧
      ∀ f : ι → Bool, a + ∑ i ∈ I, (if f i then w i else 0) ∈ S)) :
    S.card ^ (2^I.card) * (3*N) ≤ (3*N) ^ (2^I.card) := by
  classical
  induction I using Finset.induction_on generalizing S with
  | empty =>
    have h : S = ∅ := by
      by_contra ne
      obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr ne
      exact no ⟨a, fun _ => 1, by simp, by simpa using ha⟩
    simp [h]
  | @insert i I hi ih =>
    obtain ⟨d, pos, small⟩ := popular_gap hn hs
    have sel : (S.filter fun x => x+d ∈ S) ⊆ range N := (filter_subset _ _).trans hs
    have sub := ih sel (fun H => no (grow_cube hi pos H))
    let e : ℕ := 2^I.card
    have m : (max 1 (S.filter fun x => x+d ∈ S).card)^e * (3*N) ≤ (3*N)^e := by
      rcases le_total 1 (S.filter fun x => x+d ∈ S).card with h|h
      · rwa [max_eq_right h]
      rw [max_eq_left h, one_pow, one_mul]
      exact Nat.le_self_pow (by dsimp [e]; positivity) _
    rw [card_insert_of_notMem hi, pow_succ, Nat.mul_comm (2^I.card) 2]
    change S.card ^ (2*e) * (3*N) ≤ (3*N) ^ (2*e)
    calc
      _ = (S.card ^ 2)^e * (3*N) := by rw [pow_mul]
      _ ≤ (3*N*max 1 (S.filter fun x => x+d ∈ S).card)^e * (3*N) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small e)
      _ = (3*N)^e * ((max 1 (S.filter fun x => x+d ∈ S).card)^e * (3*N)) := by rw [mul_pow, Nat.mul_assoc]
      _ ≤ (3*N)^e * (3*N)^e := Nat.mul_le_mul_left _ m
      _ = (3*N) ^ (2*e) := by rw [two_mul, pow_add]

end

section
variable {ι : Type} [Fintype ι]

lemma offset_le (w : ι → ℕ) (f : ι → Bool) : (∑ i, if f i then w i else 0) ≤ ∑ i, w i := by
  apply sum_le_sum
  intro i _
  split <;> simp

/-- Split the directions in two and use the half of smaller total width.
This leaves room for a translated copy of the same cube in the columns. -/
lemma half_cube {N : ℕ} {S : Finset ℕ} (hs : S ⊆ range N)
    (cube : ∃ (a : ℕ) (u : (ι ⊕ ι) → ℕ), (∀ i ∈ (univ : Finset (ι ⊕ ι)), 0 < u i) ∧
      ∀ f : (ι ⊕ ι) → Bool, a + ∑ i, (if f i then u i else 0) ∈ S) :
    ∃ (a : ℕ) (w : ι → ℕ), (∀ i, 0 < w i) ∧ a + 2*(∑ i, w i) < N ∧
      ∀ f : ι → Bool, a + (∑ i, if f i then w i else 0) ∈ S := by
  obtain ⟨a,u,pos,h⟩ := cube
  have high : a + ((∑ i, u (Sum.inl i)) + (∑ i, u (Sum.inr i))) < N := by
    simpa [Fintype.sum_sum_type] using mem_range.mp (hs (h (fun _ => true)))
  rcases le_total (∑ i, u (Sum.inl i)) (∑ i, u (Sum.inr i)) with e|e
  · refine ⟨a, fun i => u (Sum.inl i), fun i => pos _ (mem_univ _), by dsimp; omega, ?_⟩
    intro f
    simpa [Fintype.sum_sum_type] using! h (Sum.elim f (fun _ => false))
  · refine ⟨a, fun i => u (Sum.inr i), fun i => pos _ (mem_univ _), by dsimp; omega, ?_⟩
    intro f
    simpa [Fintype.sum_sum_type] using! h (Sum.elim (fun _ => false) f)

lemma wild_pos (w : ι → ℕ) (hw : ∀ i, 0<w i) (l : Combinatorics.Line (Bool × Bool) ι) :
    0 < (∑ i, if l.idxFun i = none then w i else 0) := by
  obtain ⟨i, e⟩ := l.proper
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, mem_univ _, by simp [e, hw]⟩

lemma move (p : (Bool × Bool) → Bool) (w : ι → ℕ) (l : Combinatorics.Line (Bool × Bool) ι)
    (z : (Bool × Bool)) (h0 : p (false,false) = false) :
    (∑ i, if p (l z i) then w i else 0) =
      (∑ i, if p (l (false,false) i) then w i else 0) + (if p z then (∑ i, if l.idxFun i = none then w i else 0) else 0) := by
  by_cases hz : p z = true
  · rw [if_pos hz]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases e : l.idxFun i <;> simp [e, h0, hz]
  rw [if_neg hz, add_zero]
  apply sum_congr rfl
  intro i _
  cases e : l.idxFun i <;> simp [e, h0, hz]

end

section
variable {T : ℕ → ℕ → ℕ} {ι : Type} [Fintype ι]

lemma witness (h : Good T) {i j c : ℕ} (lt : c < T i j) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ i ∧ d ≤ j ∧
      T (i-d) j = c ∧ T i (j-d) = c ∧ T (i-d) (j-d) = c := by
  by_contra no
  exact (not_le.mpr lt) ((h i j).2 no)

/-- A weighted four-letter line gives a square of side the sum of all
variable weights. The weights need not be equal or generate distinct sums. -/
theorem high_on_cube (h : Good T) {K : ℕ}
    (hj : ∀ C : (ι → (Bool × Bool)) → Fin (K+1), ∃ l : Combinatorics.Line (Bool × Bool) ι, l.IsMono C)
    (a b : ℕ) (w : ι → ℕ) (hw : ∀ i, 0 < w i) :
    ∃ x y : ι → Bool, K < T (a + (∑ i, if x i then w i else 0)) (b + (∑ i, if y i then w i else 0)) := by
  by_contra no
  let C : (ι → (Bool × Bool)) → Fin (K+1) := fun f =>
    ⟨T (a + (∑ i, if (f i).1 then w i else 0)) (b + (∑ i, if (f i).2 then w i else 0)),
     Nat.lt_succ_of_le (not_lt.mp fun q => no ⟨_,_,q⟩)⟩
  obtain ⟨l,c,mono⟩ := hj C
  let X := a + (∑ i, if (l (false,false) i).1 then w i else 0)
  let Y := b + (∑ i, if (l (false,false) i).2 then w i else 0)
  let d := ∑ i, if l.idxFun i = none then w i else 0
  have pos : 0 < d := wild_pos w hw l
  have same (z : (Bool × Bool)) :
      T (X + (if z.1 then d else 0)) (Y + (if z.2 then d else 0)) = c.val := by
    have eq := congrArg Fin.val (mono z)
    dsimp only [C] at eq
    rw [move Prod.fst w l z rfl, move Prod.snd w l z rfl, ← Nat.add_assoc,
      ← Nat.add_assoc] at eq
    exact eq
  have ll : T X Y = c.val := by simpa using same (false,false)
  have lr : T (X+d) Y = c.val := by simpa using same (true,false)
  have ul : T X (Y+d) = c.val := by simpa using same (false,true)
  have ur : T (X+d) (Y+d) = c.val := same (true,true)
  apply (h (X+d) (Y+d)).1
  refine ⟨d, pos, by omega, by omega, ?_⟩
  simpa [ur] using And.intro ul (And.intro lr ll)

/-- If row i misses a color c in a window starting at Y, the
part after the first i columns is bounded by c. -/
lemma after_miss (h : Good T) {Y N i j c : ℕ}
    (miss : ∀ t, Y ≤ t → t < Y+N → T i t ≠ c)
    (low : Y+i ≤ j) (high : j < Y+N) : T i j ≤ c := by
  by_contra! lt
  obtain ⟨d,_,di,_,_,e,_⟩ := witness h lt
  exact miss (j-d) (by omega) (by omega) e

end

section
variable {T : ℕ → ℕ → ℕ}

/-- At any location in the board consider a triangular region of side N.
Only a power-saving number of its rows can stay below a fixed color. -/
theorem triangle (h : Good T) (K : ℕ) :
    ∃ e : ℕ, 0 < e ∧ ∀ A Y N : ℕ, 0<N → ∀ S : Finset ℕ, S ⊆ range N →
      (∀ i ∈ S, ∀ j, Y+i ≤ j → j<Y+N → T (A+i) j ≤ K) →
      S.card^e * (3*N) ≤ (3*N)^e := by
  obtain ⟨ι, fi, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Bool × Bool) (Fin (K+1))
  let I : Finset (ι ⊕ ι) := univ
  refine ⟨2^I.card, by positivity, ?_⟩
  intro A Y N hn S hs upper
  apply cube_bound I hn hs
  intro cube
  obtain ⟨a,w,pos,space,inside⟩ := half_cube hs cube
  obtain ⟨x,y,lt⟩ := high_on_cube h hj (A+a) (Y+a+(∑ i, w i)) w pos
  have bx := offset_le w x
  have by' := offset_le w y
  rw [Nat.add_assoc A] at lt
  exact (not_lt.mpr (upper _ (inside x) _ (by omega) (by omega))) lt

/-- At every offset Y almost all rows i<N contain every color up to K
somewhere in columns [Y,Y+N). The missing color can depend on the row. -/
theorem sparse_misses (h : Good T) (K : ℕ) :
    ∃ e : ℕ, 0 < e ∧ ∀ Y N : ℕ, 0<N → ∀ S : Finset ℕ, S ⊆ range N →
      (∀ i ∈ S, ∃ c ≤ K, ∀ t, Y ≤ t → t < Y+N → T i t ≠ c) →
      S.card^e * (3*N) ≤ (3*N)^e := by
  obtain ⟨e,ep,tri⟩ := triangle h K
  refine ⟨e,ep,?_⟩
  intro Y N hn S hs miss
  apply tri 0 Y N hn S hs
  intro i hi j lo up
  obtain ⟨c,ck,absent⟩ := miss i hi
  rw [zero_add]
  exact (after_miss h absent lo up).trans ck

/-- In particular, this applies to a gap in a row's own diagonal color. -/
theorem diagonal_gaps (h : Good T) (K : ℕ) :
    ∃ e : ℕ, 0 < e ∧ ∀ Y N : ℕ, 0<N → ∀ S : Finset ℕ, S ⊆ range N →
      (∀ i ∈ S, T i i ≤ K) →
      (∀ i ∈ S, ∀ t, Y ≤ t → t < Y+N → T i t ≠ T i i) →
      S.card^e * (3*N) ≤ (3*N)^e := by
  obtain ⟨e,ep,all⟩ := sparse_misses h K
  exact ⟨e,ep,fun Y N hn S hs low miss =>
    all Y N hn S hs (fun i hi => ⟨T i i,low i hi,miss i hi⟩)⟩

end

section
variable {T : ℕ → ℕ → ℕ}

/-- A linear-sized exceptional set cannot satisfy the Hilbert cube
bound once N is large. All arithmetic here is over the naturals. -/
lemma size_cut {N m e c : ℕ} (hn : 0<N) (large : N ≤ c*m)
    (small : m^e * (3*(2*N)) ≤ (3*(2*N))^e) :
    6*N ≤ (c*6)^e := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=e) hn)
  calc
    N^e * (6*N) ≤ (c*m)^e * (6*N) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left large e)
    _ = c^e * (m^e * (3*(2*N))) := by rw [mul_pow]; ring
    _ ≤ c^e * (3*(2*N))^e := Nat.mul_le_mul_left _ small
    _ = N^e * (c*6)^e := by rw [← mul_pow, ← mul_pow]; congr 1; ring

/-- If the diagonal is bounded, for every starting column the two
consecutive windows together meet nearly every row of [N,2N). -/
theorem coverage (h : Good T) (K : ℕ) (low : ∀ i, T i i ≤ K) :
    ∃ e : ℕ, 0<e ∧ ∀ c Y N : ℕ, (c*6)^e < N →
      let rows := Ico N (2*N)
      let hit := fun Y => rows.filter fun i => T i i ∈ (Ico Y (Y+N)).image (T i)
      c * (hit Y ∪ hit (Y+N)).card + N > c*N := by
  obtain ⟨e,ep,gaps⟩ := diagonal_gaps h K
  refine ⟨e,ep,?_⟩
  intro c Y N big rows hit
  let S := rows \ (hit Y ∪ hit (Y+N))
  have hn : 0<N := by omega
  have early : S ⊆ range (2*N) := by
    intro i hi
    exact mem_range.mpr (mem_Ico.mp (mem_sdiff.mp hi).1).2
  have away (i : ℕ) (hi : i ∈ S) (j : ℕ)
      (lo : Y ≤ j) (up : j < Y+2*N) : T i j ≠ T i i := by
    obtain ⟨r,no⟩ := mem_sdiff.mp hi
    intro eq
    apply no
    apply mem_union.mpr
    by_cases b : j < Y+N
    · exact Or.inl (mem_filter.mpr ⟨r,mem_image.mpr ⟨j,mem_Ico.mpr ⟨lo,b⟩,eq⟩⟩)
    · exact Or.inr (mem_filter.mpr ⟨r,mem_image.mpr ⟨j,mem_Ico.mpr ⟨by omega,by omega⟩,eq⟩⟩)
  have few : c*S.card < N := by
    have q := gaps Y (2*N) (by omega) S early (fun i _ => low i) away
    by_contra! le
    have := size_cut hn le q
    omega
  have sub : hit Y ∪ hit (Y+N) ⊆ rows :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have q : S.card + (hit Y ∪ hit (Y+N)).card = N := by
    rw [show S = rows \ (hit Y ∪ hit (Y+N)) from rfl,
      card_sdiff_add_card_eq_card sub]
    dsimp only [rows]
    rw [Nat.card_Ico]
    omega
  have tot := congrArg (c*·) q
  rw [Nat.mul_add] at tot
  omega

end

/-- In the first column block [2N,3N), at most a third of the rows
of [N,2N) return to their diagonal color for large dyadic N. -/
def H1 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Good T → ∃ k₀ : ℕ, ∀ k ≥ k₀,
    let N : ℕ := 2^k
    3 * ((Ico N (2*N)).filter fun i =>
      T i i ∈ (Ico (2*N) (3*N)).image (T i)).card ≤ N

/-- The same question in [3N,4N). We need it only at unbounded scales. -/
def H2 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Good T → ∀ k₀ : ℕ, ∃ k ≥ k₀,
    let N : ℕ := 2^k
    3 * ((Ico N (2*N)).filter fun i =>
      T i i ∈ (Ico (3*N) (4*N)).image (T i)).card ≤ N

/-- An omitted diagonal color bounds the entire diagonal, by taking
the lower left corner of a witnessing square. -/
lemma limit_of_skip {T : ℕ → ℕ → ℕ} (h : Good T) (n : ℕ)
    (no : ¬∃ k, T k k = n) : ∀ i, T i i ≤ n := by
  intro i
  by_contra! lt
  obtain ⟨d, _, _, _, _, _, e⟩ := witness h lt
  exact no ⟨i-d,e⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401737.main := by
  intro h₁ h₂ T h n
  by_contra no
  obtain ⟨e,_,many⟩ := coverage h n (limit_of_skip h n no)
  obtain ⟨b,first⟩ := h₁ T h
  obtain ⟨k,hk,second⟩ := h₂ T h (b+18^e)
  have a := first k ((Nat.le_add_right _ _).trans hk)
  have p : k < 2^k := Nat.lt_two_pow_self
  have bnd : (3*6)^e < 2^k := Nat.lt_of_le_of_lt ((Nat.le_add_left _ _).trans hk) p
  have contrast := many 3 (2*2^k) (2^k) bnd
  let N : ℕ := 2^k
  let J (a b : ℕ) := (Ico N (2*N)).filter fun i =>
    T i i ∈ (Ico a b).image (T i)
  change 3*(J (2*N) (3*N)).card ≤ N at a
  change 3*(J (3*N) (4*N)).card ≤ N at second
  change 3*(J (2*N) (2*N+N) ∪ J (2*N+N) (2*N+N+N)).card + N > 3*N at contrast
  rw [show 2*N+N = 3*N by omega, show 3*N+N = 4*N by omega] at contrast
  have := card_union_le (J (2*N) (3*N)) (J (3*N) (4*N))
  omega

end OMA.R_oeis_a401737_R2
