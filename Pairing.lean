import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
open Finset
open scoped BigOperators
namespace Pairing
noncomputable section

variable {B I E W R C : Type} [DecidableEq B] [DecidableEq I] [DecidableEq E]
-- Words are their sets of one positions.
def delta (x y : Finset B) := ((x \ y) ∪ (y \ x)).card

theorem midpoint (x y : Finset B) (e : ℕ) :
    delta x y ≤ 2*e ↔ ∃ z, delta x z ≤ e ∧ delta y z ≤ e := by
  constructor
  · intro h
    let d := (x \ y) ∪ (y \ x)
    obtain ⟨t,ht,he⟩ := exists_subset_card_eq (s := d) (show min e d.card ≤ d.card from min_le_right _ _)
    let z := (x \ t) ∪ (y ∩ t)
    have a : (x \ z) ∪ (z \ x) ⊆ t := by
      intro i hi
      simp [z] at hi
      tauto
    have b : (y \ z) ∪ (z \ y) ⊆ d \ t := by
      intro i hi
      simp [d,z] at *
      tauto
    refine ⟨z,(card_le_card a).trans (he.le.trans (min_le_left _ _)), (card_le_card b).trans ?_⟩
    have := card_sdiff_add_card_eq_card ht
    change d.card ≤ 2*e at h
    omega
  · rintro ⟨z,hx,hy⟩
    have h : (x \ y) ∪ (y \ x) ⊆ ((x \ z) ∪ (z \ x)) ∪ ((y \ z) ∪ (z \ y)) := by
      intro i hi
      simp at *
      tauto
    unfold delta at *
    exact (card_le_card h).trans ((card_union_le _ _).trans (by omega))

def Separated (side : W → R) (code : W → Finset B) (e : ℕ) :=
  ∀ x y, side x = side y → x ≠ y → 2*e < delta (code x) (code y)

-- A singleton is a legal clean probe even in a two-sided error budget.
def Readable (side : W → R) (code : W → Finset B) (has : W → E → Prop) (e : ℕ) :=
  ∃ f : R → Finset B → E → Prop, ∀ w z, delta (code w) z ≤ e →
    ∀ x, f (side w) z x ↔ has w x

omit [DecidableEq E] in
theorem recovery (side : W → R) (code : W → Finset B) (has : W → E → Prop) (e : ℕ)
    (ext : ∀ x y, (∀ a, has x a ↔ has y a) → x = y) :
    Readable side code has e ↔ Separated side code e := by
  constructor
  · rintro ⟨f,h⟩ x y he hn
    by_contra! hle
    obtain ⟨z,hx,hy⟩ := (midpoint _ _ e).mp hle
    apply hn
    apply ext
    intro a
    rw [← h x z hx a,← h y z hy a,he]
  · intro sep
    refine ⟨fun r z a => ∃ x, side x = r ∧ delta (code x) z ≤ e ∧ has x a, ?_⟩
    intro w z hz a
    constructor
    · rintro ⟨x,hx,hz',ha⟩
      have : x = w := by
        by_contra hn
        exact (not_lt.mpr ((midpoint _ _ e).mpr ⟨z,hz',hz⟩)) (sep x w hx hn)
      exact this ▸ ha
    · exact fun ha => ⟨w,rfl,hz,ha⟩

def Pack (A B : Type) [DecidableEq B] (e : ℕ) :=
  ∃ c : A → Finset B, ∀ x y, x ≠ y → 2*e < delta (c x) (c y)

theorem fibres (side : W → R) (B : Type) [DecidableEq B] (e : ℕ) :
    (∃ c : W → Finset B, Separated side c e) ↔
      ∀ r, Pack {w // side w = r} B e := by
  constructor
  · rintro ⟨c,h⟩ r
    exact ⟨fun w => c w,fun x y hn => h x y (x.property.trans y.property.symm)
      (fun hxy => hn (Subtype.ext hxy))⟩
  · intro h
    unfold Pack at h
    choose c hc using h
    refine ⟨fun w => c (side w) ⟨w,rfl⟩,?_⟩
    intro x y hxy hn
    have eq : c (side x) ⟨y,hxy.symm⟩ = c (side y) ⟨y,rfl⟩ := by
      generalize side x = a at hxy ⊢
      subst a
      rfl
    dsimp only
    rw [← eq]
    exact hc _ _ _ (fun h => hn (congrArg Subtype.val h))

theorem noiseless {A : Type} [Fintype A] [Fintype B] :
    Pack A B 0 ↔ Fintype.card A ≤ 2 ^ Fintype.card B := by
  rw [← Fintype.card_finset]
  constructor
  · rintro ⟨c,h⟩
    apply Fintype.card_le_of_injective c
    intro x y he
    by_contra hn
    have := h x y hn
    simp [he,delta] at this
  · intro h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
    refine ⟨f,fun x y hn => ?_⟩
    by_contra! hle
    apply hn
    apply f.injective
    simp [delta] at hle
    exact Subset.antisymm hle.1 hle.2

-- A roster in a fibre can be indexed by two lists of stubs, reordered
-- independently. Repeated values are allowed. A null pair can pad short rows.
theorem stubs [Fintype I] [Fintype W] (u : I → R) (v : I → C)
    (has : W → R → C → Prop)
    (ext : ∀ x y, (∀ a b, has x a b ↔ has y a b) → x = y)
    (same : ∀ w, ∃ p q : Equiv.Perm I, ∀ a b, has w a b ↔
      ∃ i, u (p i) = a ∧ v (q i) = b) :
    Fintype.card W ≤ (Fintype.card I).factorial := by
  choose p q h using same
  let f (w : W) := (p w).symm.trans (q w)
  have rep (w : W) (a : R) (b : C) :
      has w a b ↔ ∃ i, u i = a ∧ v (f w i) = b := by
    rw [h]
    constructor
    · rintro ⟨i,ha,hb⟩
      exact ⟨p w i,ha,by simpa [f] using hb⟩
    · rintro ⟨i,ha,hb⟩
      exact ⟨(p w).symm i,by simpa using ha,hb⟩
  rw [← Fintype.card_perm]
  exact Fintype.card_le_of_injective f (by
    intro x y he
    apply ext
    intro a b
    rw [rep x,rep y,he])

theorem permutations [Fintype I] [Fintype B] :
    (∃ c : Equiv.Perm I → Finset B,
      Readable (fun _ => ()) c (fun p (a : I × I) => p a.1 = a.2) 0) ↔
    (Fintype.card I).factorial ≤ 2 ^ Fintype.card B := by
  have ex : ∀ x y : Equiv.Perm I, (∀ a : I × I, x a.1 = a.2 ↔ y a.1 = a.2) → x = y :=
    fun x y h => Equiv.ext fun i => (h (i,y i)).mpr rfl
  simp_rw [recovery _ _ _ _ ex]
  rw [← Fintype.card_perm,← noiseless]
  simp [Separated,Pack]


omit [DecidableEq I] in
theorem reorder [Fintype I] [DecidableEq R] (f g : I → R)
    (h : ∀ r, (univ.filter fun i => f i = r).card = (univ.filter fun i => g i = r).card) :
    ∃ p : Equiv.Perm I, ∀ i, g (p i) = f i := by
  classical
  have q (r : R) : Nonempty ({i // f i = r} ≃ {i // g i = r}) := by
    apply Fintype.card_eq.mp
    simpa [Fintype.card_subtype] using h r
  let e := fun r => Classical.choice (q r)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

def CFF (F : I → Finset B) (U : Finset I) (k z : ℕ) :=
  ∀ i ∈ U, ∀ T ⊆ U, T.card ≤ k → i ∉ T → z ≤ (F i \ T.biUnion F).card

theorem noise {F : I → Finset B} {U : Finset I} {k z : ℕ}
    (h : CFF F U k z) (T : Finset I) (sub : T ⊆ U) (hs : T.card ≤ k+1)
    (V : Finset B) (hv : ∀ i ∈ T, F i ⊆ V) :
    T.card*z ≤ V.card := by
  let P (i : I) := F i \ (T.erase i).biUnion F
  have hd : (↑T : Set I).PairwiseDisjoint P := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro a ha hb
    exact (mem_sdiff.mp ha).2 (mem_biUnion.mpr
      ⟨j,mem_erase.mpr ⟨Ne.symm hij,hj⟩,(mem_sdiff.mp hb).1⟩)
  calc
    _ = ∑ _i ∈ T, z := by simp
    _ ≤ ∑ i ∈ T, (P i).card := sum_le_sum fun i hi =>
      h i (sub hi) _ ((erase_subset i T).trans sub) (by rw [card_erase_of_mem hi]; omega)
        (notMem_erase i T)
    _ = (T.biUnion P).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_card (by
      intro a ha
      obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
      exact hv i hi (mem_sdiff.mp ha).1)

-- A short, self-contained quadratic lower bound by peeling a heavy column.
theorem peel {F : I → Finset B} {U : Finset I} {k : ℕ} (h : CFF F U k 1)
    (V : Finset B) (hv : ∀ i ∈ U, F i ⊆ V) (big : V.card < U.card) :
    (k+1)*(k+2) ≤ 2*V.card := by
  have heavy {d : ℕ} {G : I → Finset B} {W : Finset I} {A : Finset B}
      (free : CFF G W d 1) (bound : ∀ i ∈ W, G i ⊆ A) (lt : A.card < W.card) :
      ∃ i ∈ W, d < (G i).card := by
    by_contra! small
    have priv : ∀ i ∈ W, ∃ a ∈ G i, ∀ j ∈ W, a ∈ G j → j = i := by
      intro i hi
      by_contra! bad
      let _ : Nonempty I := ⟨i⟩
      choose! f hf using bad
      let T := (G i).image f
      have sub : T ⊆ W := by
        intro j hj
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
        exact (hf a ha).1
      have out : i ∉ T := by
        intro hm
        obtain ⟨a,ha,he⟩ := mem_image.mp hm
        exact (hf a ha).2.2 he
      have res := free i hi T sub (card_image_le.trans (small i hi)) out
      have inc : G i ⊆ T.biUnion G := by
        intro a ha
        exact mem_biUnion.mpr ⟨f a,mem_image_of_mem f ha,(hf a ha).2.1⟩
      simp [sdiff_eq_empty_iff_subset.mpr inc] at res
    have ne : W.Nonempty := card_pos.mp (by omega)
    obtain ⟨i,hi⟩ := ne
    obtain ⟨b,hb,_⟩ := priv i hi
    let _ : Nonempty B := ⟨b⟩
    choose! f hf using priv
    exact lt.not_ge (card_le_card_of_injOn f (fun j hj => bound j hj (hf j hj).1)
      (fun i hi j hj eq => (hf j hj).2 i hi (eq ▸ (hf i hi).1)))
  induction k generalizing U V F with
  | zero =>
    obtain ⟨i,hi,hd⟩ := heavy h hv big
    have := card_le_card (hv i hi)
    omega
  | succ k ih =>
    obtain ⟨i,hi,hd⟩ := heavy h hv big
    let G (j : I) := F j \ F i
    have hf : CFF G (U.erase i) k 1 := by
      intro j hj T sub ht out
      have a := mem_erase.mp hj
      have r := h j a.2 (insert i T) (insert_subset hi (sub.trans (erase_subset _ _)))
        ((card_insert_le _ _).trans (by omega)) (by simp [a.1,out])
      refine r.trans (card_le_card ?_)
      intro x hx
      simp only [G,mem_sdiff,biUnion_insert,mem_union,mem_biUnion] at *
      grind
    have size := card_sdiff_add_card_eq_card (hv i hi)
    have hu := card_erase_of_mem hi
    have hh := ih hf (V \ F i) (fun j hj => sdiff_subset_sdiff (hv j (mem_erase.mp hj).2) Subset.rfl)
      (by omega)
    nlinarith


-- A tiled rectangle is indexed by (tile, row bit, orientation).
-- Its two column choices alternate with the row bit.
variable [DecidableEq R] [DecidableEq C]

def part (r : I → Bool → R) (c : I → Bool → C) (d : Bool) (i : I) : Finset (R × C) :=
  {(r i false,c i d),(r i true,c i (!d))}

def margins (S : Finset (R × C)) : (R → ℕ) × (C → ℕ) :=
  (fun a => ∑ p ∈ S, if p.1 = a then 1 else 0,
   fun a => ∑ p ∈ S, if p.2 = a then 1 else 0)

def cap (s : ℕ) (F : (R × C) → Finset B) (e : ℕ) :=
  ∀ S T, S.card ≤ s → T.card ≤ s → margins S = margins T → S ≠ T →
    2*e < delta (S.biUnion F) (T.biUnion F)

structure Tiles (r : I → Bool → R) (c : I → Bool → C) : Prop where
  rows : ∀ i, r i false ≠ r i true
  cols : ∀ i, c i false ≠ c i true
  apart : ∀ i j, i ≠ j → ∀ a b d f, (r i a,c i b) ≠ (r j d,c j f)

omit [DecidableEq R] [DecidableEq C] in
theorem grid {U V : Type} (p : U × Bool ↪ R) (q : V × Bool ↪ C) :
    Tiles (fun i : U × V => fun d => p (i.1,d)) (fun i => fun d => q (i.2,d)) := by
  constructor
  · intro i h
    simpa using p.injective h
  · intro i h
    simpa using q.injective h
  · intro i j h a b d f he
    exact h (Prod.ext (congrArg (@Prod.fst U Bool) (p.injective (congrArg Prod.fst he)))
      (congrArg (@Prod.fst V Bool) (q.injective (congrArg Prod.snd he))))

variable {r : I → Bool → R} {c : I → Bool → C} {s e k : ℕ}

omit [DecidableEq I] in
theorem part_size (r : I → Bool → R) (c : I → Bool → C) (d : Bool) (i : I) :
    (part r c d i).card ≤ 2 := by
  unfold part
  exact (card_insert_le _ _).trans (by simp)

omit [DecidableEq I] in
theorem common (h : Tiles r c) (i : I) (A : Finset (R × C))
    (hd : ∀ d, Disjoint (part r c d i) A) :
    margins (part r c false i ∪ A) = margins (part r c true i ∪ A) ∧
    part r c false i ∪ A ≠ part r c true i ∪ A := by
  constructor
  · unfold margins
    simp only [sum_union (hd _),Prod.mk.injEq]
    constructor <;> funext a <;> simp [part,h.rows i,add_comm,-sum_boole]
  · intro he
    have mem : (r i false,c i false) ∈ part r c false i := by simp [part]
    have ha := disjoint_left.mp (hd false) mem
    have m := mem_union_left A mem
    rw [he] at m
    simp [part,ha,h.rows i,h.cols i] at m

def lit (F : R × C → Finset B) (r : I → Bool → R) (c : I → Bool → C)
    (i : I) := ((part r c false i ∪ part r c true i).biUnion F)

-- All four edges of each background tile are legal for general sets.
omit [DecidableEq I] in
theorem tiled (h : Tiles r c) (F : R × C → Finset B) (ok : cap s F e)
    (hk : 4*k+2 ≤ s) (U : Finset I) :
    CFF (lit F r c) U k (2*e+1) := by
  intro i _ T _ ht out
  let tile := fun j => part r c false j ∪ part r c true j
  let A := T.biUnion tile
  have size (d) : (part r c d i ∪ A).card ≤ s := by
    have ua : A.card ≤ ∑ _j ∈ T, 4 := card_biUnion_le.trans
      (sum_le_sum fun j _ => (card_union_le _ _).trans
        (Nat.add_le_add (part_size _ _ _ _) (part_size _ _ _ _)))
    simp at ua
    have b := part_size r c d i
    exact (card_union_le _ _).trans (by omega)
  have hd (d) : Disjoint (part r c d i) A := by
    apply disjoint_left.mpr
    intro x hx ha
    obtain ⟨j,hj,hm⟩ := mem_biUnion.mp ha
    have sep := h.apart i j (fun he => out (he.symm ▸ hj))
    simp only [tile,part,mem_union,mem_insert,mem_singleton] at hx hm
    rcases hx with rfl|rfl <;> rcases hm with (a|a)|(a|a) <;> exact sep _ _ _ _ a
  obtain ⟨same,ne⟩ := common h i A hd
  have dist := ok _ _ (size false) (size true) same ne
  apply Nat.le_trans dist
  apply card_le_card
  intro b hb
  rw [union_biUnion,union_biUnion] at hb
  have he : T.biUnion (lit F r c) = A.biUnion F := by
    ext a
    simp [A,tile,lit,mem_biUnion]
    grind
  rw [he]
  unfold lit
  rw [union_biUnion]
  simp only [mem_union,mem_sdiff] at *
  tauto

-- Sufficiency, even without access to the margins.
theorem sufficient (U : Finset (R × C)) (F : R × C → Finset B)
    (h : CFF F U s (2*e+1)) (S T : Finset (R × C)) (hs : S ⊆ U) (ht : T ⊆ U)
    (a : S.card ≤ s) (b : T.card ≤ s) (ne : S ≠ T) :
    2*e < delta (S.biUnion F) (T.biUnion F) := by
  by_cases st : S ⊆ T
  · obtain ⟨i,hi,ho⟩ := not_subset.mp (show ¬ T ⊆ S from fun ts => ne (Subset.antisymm st ts))
    refine (h i (ht hi) S hs a ho).trans (card_le_card ?_)
    intro x hx
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨i,hi,(mem_sdiff.mp hx).1⟩,(mem_sdiff.mp hx).2⟩)
  · obtain ⟨i,hi,ho⟩ := not_subset.mp st
    refine (h i (hs hi) T ht b ho).trans (card_le_card ?_)
    intro x hx
    exact mem_union_left _ (mem_sdiff.mpr
      ⟨mem_biUnion.mpr ⟨i,hi,(mem_sdiff.mp hx).1⟩,(mem_sdiff.mp hx).2⟩)


-- Directed witness sets with bounded outdegree. Iteratively delete a vertex
-- with at most k incoming neighbours together with its closed neighbourhood.
theorem thin (U : Finset I) (N : I → Finset I)
    (lim : ∀ i ∈ U, (N i).card ≤ k) :
    ∃ V ⊆ U, U.card ≤ (2*k+1)*V.card ∧
      ∀ i ∈ V, ∀ j ∈ V, i ≠ j → j ∉ N i := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hn : U.Nonempty
    · let inc (i) := U.filter (fun j => i ∈ N j)
      have sum : ∑ i ∈ U, (inc i).card ≤ ∑ _i ∈ U, k := by
        simp only [inc,card_filter]
        rw [Finset.sum_comm]
        apply sum_le_sum
        intro j hj
        rw [← card_filter]
        exact (card_le_card (show U.filter (· ∈ N j) ⊆ N j from
          fun _ h => (mem_filter.mp h).2)).trans (lim j hj)
      obtain ⟨i,hi,deg⟩ := exists_le_of_sum_le hn sum
      let D := insert i (N i ∪ inc i)
      let A := U \ D
      have inD : i ∈ D := mem_insert_self _ _
      have ss : A ⊆ U := sdiff_subset
      have lt : A ⊂ U := ⟨ss,fun h => (mem_sdiff.mp (h hi)).2 inD⟩
      obtain ⟨V,hv,bnd,ind⟩ := ih A lt (fun j hj => lim j (ss hj))
      have notD (j) (hj : j ∈ V) := (mem_sdiff.mp (hv hj)).2
      have iv : i ∉ V := fun h => notD i h inD
      refine ⟨insert i V,insert_subset hi (hv.trans ss),?_,?_⟩
      · have m : D.card ≤ k+k+1 := (card_insert_le _ _).trans
          (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add (lim i hi) deg)) _)
        have mx : U.card ≤ A.card + D.card := (card_le_card
          (show U ⊆ A ∪ D by intro x hx; simp [A,hx])).trans (card_union_le _ _)
        rw [card_insert_of_notMem iv,Nat.mul_add,Nat.mul_one]
        omega
      · intro x hx y hy hne
        rcases mem_insert.mp hx with hx'|hx' <;> rcases mem_insert.mp hy with hy'|hy'
        · exact (hne (hx'.trans hy'.symm)).elim
        · subst x
          exact fun h => notD y hy' (mem_insert_of_mem (mem_union_left _ h))
        · subst y
          exact fun h => notD x hx' (mem_insert_of_mem (mem_union_right _
            (mem_filter.mpr ⟨ss (hv hx'),h⟩)))
        · exact ind x hx' y hy' hne
    · simp only [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨∅,Subset.rfl,by simp,by simp⟩

-- Switching a single tile against a legal oriented background.
def Switch (F G : I → Finset B) (U : Finset I) (k e : ℕ) :=
  ∀ i ∈ U, ∀ S ⊆ U, ∀ T ⊆ U, S.card ≤ k → T.card ≤ k →
    i ∉ S → i ∉ T → Disjoint S T →
    let H := S.biUnion F ∪ T.biUnion G
    2*e < delta (F i ∪ H) (G i ∪ H)

theorem orient {U : Finset I} {F G : I → Finset B} (sep : Switch F G U k e) :
    ∃ V ⊆ U, U.card ≤ (2*k+2)*V.card ∧ (CFF F V k (e+1) ∨ CFF G V k (e+1)) := by
  classical
  let Bad (i) := ∃ S ⊆ U, S.card ≤ k ∧ i ∉ S ∧ (F i \ S.biUnion F).card ≤ e
  let W := U.filter Bad
  let A := U \ W
  have sub : W ⊆ U := filter_subset _ _
  by_cases h : U.card ≤ (2*k+2)*A.card
  · refine ⟨A,sdiff_subset,h,Or.inl ?_⟩
    intro i hi T ht size out
    by_contra! few
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,T,ht.trans sdiff_subset,
      size,out,by omega⟩)
  · have witness (i) (hi : i ∈ W) : ∃ S ⊆ U, S.card ≤ k ∧ i ∉ S ∧
        (F i \ S.biUnion F).card ≤ e := (mem_filter.mp hi).2
    choose! N hn using witness
    obtain ⟨V,hv,sz,ind⟩ := thin W N (k:=k) (fun i hi => (hn i hi).2.1)
    refine ⟨V,hv.trans sub,?_,Or.inr ?_⟩
    · have eq : A.card + W.card = U.card := card_sdiff_add_card_eq_card sub
      have : A.card ≤ V.card := by
        by_contra! lt
        nlinarith
      nlinarith
    · intro i hi T ht size out
      obtain ⟨ns,nsize,ni,left⟩ := hn i (hv hi)
      have d : Disjoint (N i) T := disjoint_left.mpr fun j hj jt =>
        ind i hi j (ht jt) (fun he => out (he.symm ▸ jt)) hj
      have dist := sep i (sub (hv hi)) (N i) ns T (ht.trans (hv.trans sub)) nsize size ni out d
      let H := (N i).biUnion F ∪ T.biUnion G
      have m : delta (F i ∪ H) (G i ∪ H) ≤
          (F i \ (N i).biUnion F).card + (G i \ T.biUnion G).card := by
        refine (card_le_card ?_).trans (card_union_le _ _)
        intro a ha
        simp only [mem_union,H,mem_sdiff] at ha ⊢
        tauto
      change 2*e < delta (F i ∪ H) (G i ∪ H) at dist
      omega


-- Matching-only test family. S and T specify disjoint subsets of blocks.
-- Each local row occurs once and its local columns are permuted.
def pattern (S T : Finset I) :=
  S.biUnion (part Prod.mk Prod.mk false) ∪ T.biUnion (part Prod.mk Prod.mk true)

def IsMatch (W : Finset (R × C)) :=
  (∀ x ∈ W, ∀ y ∈ W, x.1 = y.1 → x = y) ∧
  (∀ x ∈ W, ∀ y ∈ W, x.2 = y.2 → x = y)

theorem pattern_ok (S T : Finset I) (hd : Disjoint S T) :
    IsMatch (pattern S T) ∧ (pattern S T).card ≤ 2*S.card+2*T.card := by
  constructor
  · have d := disjoint_left.mp hd
    constructor <;> intro x hx y hy eq <;>
      simp only [pattern,mem_union,mem_biUnion,part,mem_insert,mem_singleton] at hx hy <;>
      grind
  · have a (A : Finset I) (d : Bool) : (A.biUnion (part Prod.mk Prod.mk d)).card ≤ 2*A.card := by
      have z := card_biUnion_le (s:=A) (t:=part Prod.mk Prod.mk d)
      exact z.trans ((sum_le_sum (fun i _ => part_size _ _ d i)).trans (by simp [mul_comm]))
    exact (card_union_le _ _).trans (Nat.add_le_add (a _ _) (a _ _))

theorem matching (F : ((I × Bool) × (I × Bool)) → Finset B) (U : Finset I)
    (hk : 4*k+2 ≤ s)
    (ok : ∀ S T, IsMatch S → IsMatch T → S.card ≤ s → T.card ≤ s →
      margins S = margins T → S ≠ T → 2*e < delta (S.biUnion F) (T.biUnion F)) :
    ∃ V ⊆ U, U.card ≤ (2*k+2)*V.card ∧
      ∃ d, CFF (fun i => (part Prod.mk Prod.mk d i).biUnion F) V k (e+1) := by
  let f (d) (i : I) := (part Prod.mk Prod.mk d i).biUnion F
  have sw : Switch (f false) (f true) U k e := by
    intro i _ S _ T _ a b is' it hd
    have x := pattern_ok (insert i S) T (disjoint_insert_left.mpr ⟨it,hd⟩)
    have y := pattern_ok S (insert i T) (disjoint_insert_right.mpr ⟨is',hd⟩)
    have hx : pattern (insert i S) T = part Prod.mk Prod.mk false i ∪ pattern S T := by
      simp [pattern,union_assoc]
    have hy : pattern S (insert i T) = part Prod.mk Prod.mk true i ∪ pattern S T := by
      simp [pattern,union_left_comm]
    rw [hx,card_insert_of_notMem is'] at x
    rw [hy,card_insert_of_notMem it] at y
    have tile : Tiles (I:=I) (@Prod.mk I Bool) (@Prod.mk I Bool) := by
      constructor <;> simp_all only [ne_eq,Prod.mk.injEq,Bool.false_eq_true,and_false,not_false_eq_true] <;> grind
    have dis (d : Bool) : Disjoint (part Prod.mk Prod.mk d i) (pattern S T) := by
      apply disjoint_left.mpr
      intro v hv hm
      simp only [pattern,part,mem_union,mem_insert,mem_singleton,mem_biUnion] at hv hm
      grind
    obtain ⟨same,ne⟩ := common tile i _ dis
    have w := ok _ _ x.1 y.1 (x.2.trans (by omega)) (y.2.trans (by omega)) same ne
    have eq : (pattern S T).biUnion F = S.biUnion (f false) ∪ T.biUnion (f true) := by
      ext u
      simp only [pattern,union_biUnion,mem_union,mem_biUnion,f]
      grind
    rw [union_biUnion,union_biUnion,eq] at w
    exact w
  obtain ⟨V,hv,sz,h⟩ := orient sw
  exact ⟨V,hv,sz,h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)⟩


omit [DecidableEq I] in
theorem overlap (F : I → Finset B) (U : Finset I) (s z L : ℕ)
    (heavy : ∀ i ∈ U, s*L+z ≤ (F i).card)
    (pair : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → (F i ∩ F j).card ≤ L) :
    CFF F U s z := by
  intro i hi T sub size out
  have h : F i ∩ T.biUnion F ⊆ T.biUnion (fun j => F i ∩ F j) := by
    intro a ha
    obtain ⟨m,t⟩ := mem_inter.mp ha
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp t
    exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨m,hx⟩⟩
  have w : (F i ∩ T.biUnion F).card ≤ s*L := by
    refine (card_le_card h).trans (card_biUnion_le.trans ?_)
    exact (sum_le_sum (fun j hj => pair i hi j (sub hj) (by rintro rfl; contradiction))).trans
      (by simpa using Nat.mul_le_mul_right L size)
  have := card_sdiff_add_card_inter (F i) (T.biUnion F)
  specialize heavy i hi
  omega

-- Repeated Kautz-Singleton columns from polynomial evaluations.
open Polynomial in
omit [DecidableEq I] in
theorem polynomial [Fintype I] (s L t : ℕ) (hs : 0 < s)
    (hn : Fintype.card I ≤ s^(L+1)) :
    ∃ q : ℕ, q.Prime ∧ s*(L+1) < q ∧ q ≤ 2*(s*(L+1)) ∧
      ∃ F : I → Finset ((ZMod q × ZMod q) × Fin t), CFF F univ s (s*t) := by
  obtain ⟨q,hq,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (s*(L+1)) (by positivity)
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : NeZero q := ⟨hq.ne_zero⟩
  have sq : s ≤ q := by rw [Nat.mul_add,Nat.mul_one] at lo; omega
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin (L+1) → ZMod q) by
      rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
      exact hn.trans (Nat.pow_le_pow_left sq _))
  let p (i) := (degreeLTEquiv (ZMod q) (L+1)).symm (a i)
  let f (i) (x : ZMod q) := (x,(p i).val.eval x)
  let G (i) := univ.image (f i)
  refine ⟨q,hq,lo,hi,fun i => G i ×ˢ (univ : Finset (Fin t)),?_⟩
  apply overlap _ _ _ _ (L*t)
  · intro i _
    have inj : Function.Injective (f i) := fun _ _ eq => congrArg Prod.fst eq
    simp only [card_product,G,card_image_of_injective _ inj,card_univ,ZMod.card,Fintype.card_fin]
    rw [← Nat.mul_assoc,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by rw [Nat.mul_add,Nat.mul_one] at lo; omega)
  · intro i _ j _ ne
    have nz : (p i).val - (p j).val ≠ 0 := by
      intro he
      exact ne (a.injective ((degreeLTEquiv (ZMod q) (L+1)).symm.injective
        (Subtype.ext (sub_eq_zero.mp he))))
    let H := (p i).val - (p j).val
    have deg : H.natDegree ≤ L := Nat.lt_succ_iff.mp
      ((natDegree_lt_iff_degree_lt nz).mpr (mem_degreeLT.mp
        ((degreeLT (ZMod q) (L+1)).sub_mem (p i).property (p j).property)))
    have bound : G i ∩ G j ⊆ H.roots.toFinset.image (f i) := by
      intro b hb
      obtain ⟨m,n⟩ := mem_inter.mp hb
      obtain ⟨x,_,rfl⟩ := mem_image.mp m
      obtain ⟨y,_,he⟩ := mem_image.mp n
      have hy : y = x := congrArg Prod.fst he
      subst y
      refine mem_image.mpr ⟨x,Multiset.mem_toFinset.mpr ((mem_roots nz).mpr ?_),rfl⟩
      rw [IsRoot.def,eval_sub,sub_eq_zero]
      exact (congrArg Prod.snd he).symm
    have sz : (G i ∩ G j).card ≤ L :=
      (card_le_card bound).trans (card_image_le.trans
        ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans deg)))
    have inc : ((G i ×ˢ (univ : Finset (Fin t))) ∩ (G j ×ˢ univ)) ⊆ ((G i ∩ G j) ×ˢ univ) := by
      intro x hx
      simpa using hx
    exact (card_le_card inc).trans (by simpa using Nat.mul_le_mul_right t sz)



-- Cost of a row even when its tests can be chosen anew for this fibre.
-- At a bright endpoint there is at most one switch whose removal kills a bit.
def flipAt (i : I) (x : I → Bool) := Function.update x i (!x i)
def face [Fintype I] (F : I → Bool → Finset B) (x : I → Bool) :=
  univ.biUnion fun i => F i (x i)

theorem sensitivity [Fintype I] [Fintype B] (F : I → Bool → Finset B) (D : ℕ)
    (h : ∀ x i, D ≤ delta (face F x) (face F (flipAt i x))) :
    Fintype.card I * D ≤ Fintype.card B := by
  let diff (x : I → Bool) (i : I) := face F x \ face F (flipAt i x)
  have inv (i : I) : Function.Involutive (flipAt i) := by
    intro x
    funext j
    by_cases he : j = i
    · subst j; simp [flipAt]
    · simp [flipAt, he]
  let lost (x : I → Bool) := univ.biUnion (diff x)
  have active (x : I → Bool) (i : I) (b : B) (hm : b ∈ diff x i) :
      b ∈ F i (x i) ∧ ∀ j, j ≠ i → b ∉ F j (x j) := by
    have off (j) (ne : j ≠ i) (m : b ∈ F j (x j)) : False := by
      apply (mem_sdiff.mp hm).2
      exact mem_biUnion.mpr ⟨j,mem_univ _,by simpa [flipAt,ne] using m⟩
    obtain ⟨j,_,m⟩ := mem_biUnion.mp (mem_sdiff.mp hm).1
    exact ⟨by by_cases he : j = i
              · subst j; exact m
              · exact (off j he m).elim,off⟩
  have count (x) : ∑ i, (diff x i).card = (lost x).card := by
    symm
    apply card_biUnion
    intro i _ j _ hij
    apply disjoint_left.mpr
    exact fun b hi hj => (active _ _ _ hi).2 j (Ne.symm hij) (active _ _ _ hj).1
  let hit (x : I → Bool) (b : B) : ℕ := if b ∈ lost x then 1 else 0
  have half (b : B) : (∑ x, hit x b) + (∑ x, hit x b) ≤ ∑ _x : I → Bool, 1 := by
    by_cases any : ∃ i d, b ∈ F i d
    · obtain ⟨i,d,lit⟩ := any
      have force (x : I → Bool) (he : x i = d) (hx : b ∈ lost x) :
          b ∉ lost (flipAt i x) := by
        obtain ⟨j,_,m⟩ := mem_biUnion.mp hx
        have hji : i = j := by
          by_contra ne
          exact (active _ _ _ m).2 i ne (he.symm ▸ lit)
        subst j
        intro bad
        obtain ⟨v,_,hv⟩ := mem_biUnion.mp bad
        exact (mem_sdiff.mp m).2 (mem_sdiff.mp hv).1
      have push (x) (hx : b ∈ lost x) : b ∉ lost (flipAt i x) := by
        by_cases he : x i = d
        · exact force x he hx
        · have hh : flipAt i x i = d := by
            simp only [flipAt, Function.update_self]
            cases h' : x i <;> cases d <;> simp_all only [Bool.not_false,Bool.not_true,ne_eq]
          intro hy
          exact force _ hh hy (by rw [inv i x]; exact hx)
      have eq : ∑ x, hit x b = ∑ x, hit (flipAt i x) b :=
        Fintype.sum_equiv (inv i).toPerm _ _ (fun x => congrArg (fun t => hit t b) (inv i x).symm)
      conv_lhs => rhs; rw [eq]
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro x _
      by_cases hx : b ∈ lost x
      · simp [hit,hx,push x hx]
      · simp only [hit,ite_eq_right hx,zero_add]; split <;> decide
    · have no (x) : b ∉ lost x := by
        intro hx
        obtain ⟨i,_,hm⟩ := mem_biUnion.mp hx
        exact any ⟨i,x i,(active _ _ _ hm).1⟩
      simp [hit,no]
  have total : ∑ x, ((∑ i, (diff x i).card) + ∑ i, (diff x i).card) ≤
      ∑ _x : I → Bool, Fintype.card B := by
    have eq (x) : (lost x).card = ∑ b, hit x b := by
      simp [hit]
    simp_rw [count,eq]
    rw [sum_add_distrib,sum_comm,← sum_add_distrib]
    have H := sum_le_sum (s:=univ) (fun b _ => half b)
    simpa only [sum_const,card_univ,smul_eq_mul,one_mul,mul_one,mul_comm] using H
  have perm (i : I) :
      ∑ x, (diff (flipAt i x) i).card = ∑ x, (diff x i).card :=
    Fintype.sum_equiv (inv i).toPerm _ _ (fun _ => rfl)
  have bound : ∑ _x : I → Bool, ∑ _i : I, D ≤
      ∑ _x : I → Bool, Fintype.card B := by
    calc
      _ ≤ ∑ x : I → Bool, ∑ i, ((diff x i).card + (diff (flipAt i x) i).card) := by
        apply sum_le_sum
        intro x _
        apply sum_le_sum
        intro i _
        refine (h x i).trans ?_
        unfold diff
        rw [inv i x]
        exact card_union_le _ _
      _ = ∑ x : I → Bool, ((∑ i, (diff x i).card) + ∑ i, (diff x i).card) := by
        simp only [sum_add_distrib]
        congr 1
        rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun x i => (diff x i).card)]
        exact sum_congr rfl (fun i _ => perm i)
      _ ≤ _ := total
  simp only [sum_const,card_univ,smul_eq_mul] at bound
  have hpos : 0 < Fintype.card (I → Bool) := Fintype.card_pos
  exact Nat.le_of_mul_le_mul_left bound hpos



-- Sharp on the switch cube itself, even requiring every pair to separate.
theorem cube_upper [Fintype I] (D : ℕ) :
    ∃ F : I → Bool → Finset (I × Fin D), ∀ x y : I → Bool, x ≠ y →
      D ≤ delta (face F x) (face F y) := by
  let F (i : I) (d : Bool) : Finset (I × Fin D) :=
    if d then univ.image (fun a => (i,a)) else ∅
  have mem (x : I → Bool) (i : I) (a : Fin D) : (i,a) ∈ face F x ↔ x i = true := by
    rw [face,mem_biUnion]
    constructor
    · rintro ⟨j,_,h⟩
      by_cases hx : x j = true
      · simp [F,hx] at h
        exact h ▸ hx
      · simp [F,hx] at h
    · intro hx
      exact ⟨i,mem_univ _,by simp [F,hx]⟩
  refine ⟨F,?_⟩
  intro x y ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have n : D = (univ : Finset (Fin D)).card := by simp
  refine n.le.trans (card_le_card_of_injOn (fun a => (i,a)) ?_ ?_)
  · intro a _
    simp only [mem_coe,mem_union,mem_sdiff,mem]
    cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at hi ⊢
  · exact fun _ _ _ _ he => congrArg Prod.snd he

def masks (B : Type) [Fintype B] (r : ℕ) :=
  (univ : Finset (Finset B)).filter (fun t => t.card ≤ r)

omit [DecidableEq B] in
theorem volume [Fintype B] (r : ℕ) :
    (masks B r).card * 2^(Fintype.card B-r) ≤ 3^Fintype.card B := by
  let b := Fintype.card B
  calc
    _ = ∑ _i ∈ masks B r, 2^(b-r) := by simp [b]
    _ ≤ ∑ i ∈ masks B r, (1:ℕ)^i.card * 2^(b-i.card) := by
      apply sum_le_sum
      intro i hi
      rw [one_pow,one_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (mem_filter.mp hi).2 _)
    _ ≤ ∑ i ∈ (univ : Finset B).powerset, (1:ℕ)^i.card * 2^(b-i.card) := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun i _ => mem_powerset.mpr (subset_univ i)
      · intros; exact Nat.zero_le _
    _ = _ := by simpa [b] using sum_pow_mul_eq_add_pow (1:ℕ) 2 (univ : Finset B)

theorem greedy [Fintype B] (e m : ℕ)
    (fit : m * (masks B (2*e)).card < 2^Fintype.card B) :
    ∃ A : Finset (Finset B), A.card = m ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2*e < delta x y := by
  induction m with
  | zero => exact ⟨∅,by simp⟩
  | succ m ih =>
    obtain ⟨A,sz,sep⟩ := ih (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) fit)
    let D := masks B (2*e)
    let ball (x : Finset B) := D.image fun u => (x \ u) ∪ (u \ x)
    have size : (A.biUnion ball).card < (univ : Finset (Finset B)).card := by
      rw [card_univ,Fintype.card_finset]
      apply lt_of_le_of_lt card_biUnion_le
      have b : ∑ x ∈ A, (ball x).card ≤ ∑ _ ∈ A, D.card := sum_le_sum fun _ _ => card_image_le
      rw [sum_const,sz,smul_eq_mul] at b
      exact lt_of_le_of_lt (b.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) fit
    obtain ⟨y,_,outside⟩ := exists_mem_notMem_of_card_lt_card size
    have far (x) (hx : x ∈ A) : 2*e < delta x y := by
      by_contra! h
      apply outside
      refine mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨(x \ y) ∪ (y \ x),
        mem_filter.mpr ⟨mem_univ _,h⟩,?_⟩⟩
      ext a
      simp only [mem_union,mem_sdiff]
      tauto
    have out : y ∉ A := by
      intro hy
      have f := far y hy
      simp [delta] at f
    refine ⟨insert y A,by rw [card_insert_of_notMem out,sz],?_⟩
    intro x hx z hz ne
    rcases mem_insert.mp hx with h1|h1 <;> rcases mem_insert.mp hz with h2|h2
    · exact (ne (h1.trans h2.symm)).elim
    · rw [h1,delta,union_comm]
      exact far z h2
    · rw [h2]
      exact far x h1
    · exact sep x h1 z h2 ne

-- A loose explicit binary coding bound with additive error overhead.
theorem adaptive [Fintype W] (e H : ℕ) (small : Fintype.card W ≤ 2^H) :
    Pack W (Fin (4*(H+2*e+1))) e := by
  let j := H+2*e+1
  let b := 4*j
  have w : 2^(H+2*e) * 3^b < 2^b * 2^b := by
    have hh : 2^(H+2*e) ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) (by unfold j; omega)
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ hh) ?_
    unfold b
    rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
    exact Nat.pow_lt_pow_left (by decide) (by unfold j; omega)
  have v := volume (B:=Fin b) (2*e)
  rw [Fintype.card_fin] at v
  have h : Fintype.card W * (masks (Fin b) (2*e)).card < 2^Fintype.card (Fin b) := by
    rw [Fintype.card_fin]
    have hbe : 2*e ≤ b := by unfold b j; omega
    apply Nat.lt_of_mul_lt_mul_right (a := 2^b)
    calc
      _ = Fintype.card W * 2^(2*e) * ((masks (Fin b) (2*e)).card * 2^(b-2*e)) := by
        rw [show 2^b = (2:ℕ)^(2*e)*2^(b-2*e) from by rw [← pow_add,Nat.add_sub_of_le hbe]]
        ac_rfl
      _ ≤ 2^(H+2*e) * 3^b := by
        rw [pow_add]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ small) v
      _ < _ := w
  obtain ⟨A,sz,sep⟩ := greedy e _ h
  let f := Fintype.equivOfCardEq (α := W) (β := ↥A) (by rw [Fintype.card_coe,sz])
  exact ⟨fun x => (f x).val,fun x y hn => sep _ (f x).property _ (f y).property
    (fun he => hn (f.injective (Subtype.ext he)))⟩


-- Finite numerical lower bound. No asymptotics or literature constants.
theorem tiled_cost [Fintype B] (h : Tiles r c) (F : R × C → Finset B)
    (ok : cap s F e) (hk : 4*k+2 ≤ s) (U : Finset I) (hu : k+1 ≤ U.card) :
    (U.card ≤ Fintype.card B ∨ (k+1)*(k+2) ≤ 2*Fintype.card B) ∧
    (k+1)*(2*e+1) ≤ Fintype.card B := by
  have free := tiled h F ok hk U
  constructor
  · by_cases big : U.card ≤ Fintype.card B
    · exact Or.inl big
    · right
      have b := peel (F:=lit F r c) (U:=U) (k:=k)
        (fun i hi T a b d => (show 1 ≤ 2*e+1 by omega).trans (free i hi T a b d))
        univ (fun _ _ => subset_univ _) (by simpa using lt_of_not_ge big)
      simpa using b
  · obtain ⟨T,sub,size⟩ := exists_subset_card_eq hu
    have g := noise free T sub size.le univ (fun _ _ => subset_univ _)
    simpa [size] using g

-- Attach a distinct recorded row to each symbol code.
theorem row_tags [Fintype I] (code : W → Finset B) (e : ℕ)
    (safe : ∀ a b, a ≠ b → 2*e < delta (code a) (code b)) :
    ∃ F : (I × W) → Finset (I × B), ∀ x y : I → W, x ≠ y →
      2*e < delta (univ.biUnion fun i => F (i,x i))
        (univ.biUnion fun i => F (i,y i)) := by
  let f (i : I) (b : B) := (i,b)
  refine ⟨fun a => (code a.2).image (f a.1),?_⟩
  intro x y ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  refine (safe _ _ hi).trans_le (card_le_card_of_injOn (f i) ?_ ?_)
  · intro b hb
    have mem (v : I → W) : f i b ∈ (univ.biUnion fun j => (code (v j)).image (f j)) ↔
        b ∈ code (v i) := by simp [f]
    simp only [mem_coe,mem_union,mem_sdiff,mem] at *
    exact hb
  · intro a _ b _ eq
    exact congrArg Prod.snd eq

-- Exact reduction all the way from a singleton oracle on the allowed family.
omit [DecidableEq I] in
theorem fixed_iff (s e : ℕ) (F : R × C → Finset B) :
    Readable (fun x : {S : Finset (R × C) // S.card ≤ s} => margins x.val)
      (fun x => x.val.biUnion F) (fun x a => a ∈ x.val) e ↔ cap s F e := by
  rw [recovery]
  · constructor
    · intro h S T hs ht same ne
      exact h ⟨S,hs⟩ ⟨T,ht⟩ same (fun he => ne (congrArg Subtype.val he))
    · intro h S T same ne
      exact h S.val T.val S.property T.property same (fun he => ne (Subtype.ext he))
  · exact fun x y h => Subtype.ext (Finset.ext h)

-- Even both messages corrupted separately still give the full intersection.
omit [DecidableEq E] [DecidableEq R] in
theorem both (side : W → R) (code : W → Finset B) (has : W → E → Prop)
    (oracle : Readable side code has e) :
    ∃ f : R → Finset B → R → Finset B → E → Prop, ∀ x y u v,
      delta (code x) u ≤ e → delta (code y) v ≤ e →
      ∀ a, f (side x) u (side y) v a ↔ has x a ∧ has y a := by
  obtain ⟨test,h⟩ := oracle
  exact ⟨fun a u b v t => test a u t ∧ test b v t,
    fun x y u v hx hy a => and_congr (h x u hx a) (h y v hy a)⟩

-- From counted marginals to a permutation of stubs, with no distinctness requirement.
theorem counted [Fintype I] [Fintype W] (u : I → R) (v : I → C)
    (a : W → I → R) (b : W → I → C)
    (row : ∀ w r, (univ.filter fun i => a w i = r).card = (univ.filter fun i => u i = r).card)
    (col : ∀ w c, (univ.filter fun i => b w i = c).card = (univ.filter fun i => v i = c).card)
    (ex : ∀ x y, (∀ r c, (∃ i, a x i = r ∧ b x i = c) ↔ (∃ i, a y i = r ∧ b y i = c)) → x = y) :
    Fintype.card W ≤ (Fintype.card I).factorial := by
  apply stubs u v (fun w r c => ∃ i, a w i = r ∧ b w i = c) ex
  intro w
  obtain ⟨p,hp⟩ := reorder _ _ (row w)
  obtain ⟨q,hq⟩ := reorder _ _ (col w)
  exact ⟨p,q,by simp [hp,hq]⟩

#print axioms midpoint
#print axioms recovery
#print axioms fibres
#print axioms noiseless
#print axioms stubs
#print axioms permutations
#print axioms reorder
#print axioms noise
#print axioms peel
#print axioms grid
#print axioms part_size
#print axioms common
#print axioms tiled
#print axioms sufficient
#print axioms thin
#print axioms orient
#print axioms pattern_ok
#print axioms matching
#print axioms overlap
#print axioms polynomial
#print axioms sensitivity
#print axioms cube_upper
#print axioms volume
#print axioms greedy
#print axioms adaptive
#print axioms tiled_cost
#print axioms row_tags
#print axioms fixed_iff
#print axioms both
#print axioms counted
end
end Pairing

