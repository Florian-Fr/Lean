module

public import TopComb.KneserProducts.Categorical
public import TopComb.Kneser.MultipleKneser
public import TopComb.Graph.LoopGraph

@[expose] public section

/-!
# Altermatic numbers of graphs and products

Use the ordinary categorical product of simple graphs. A two-row matching
in two Kneser representations maps to an edge in this product, giving the
altermatic lower bound of §3.2 of arXiv:1410.3021.
-/

noncomputable section

namespace TopComb.KneserProducts

open SimpleGraph
open scoped ENat

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Ordinary categorical product of two simple graphs. -/
def tensor (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj := prodRel G.Adj H.Adj
  symm := inferInstance
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

lemma tensor_upper (G : SimpleGraph V) (H : SimpleGraph W) :
    (tensor G H).chromaticNumber ≤ min G.chromaticNumber H.chromaticNumber :=
  le_min (chromaticNumber_mono_of_hom ⟨Prod.fst, fun {_ _} e => e.1⟩)
    (chromaticNumber_mono_of_hom ⟨Prod.snd, fun {_ _} e => e.2⟩)

/-- Finite family whose Kneser graph is homomorphically equivalent to `G`. -/
structure Representation (G : SimpleGraph V) where
  /-- Ground set. -/
  ground : Type
  /-- Finiteness of the ground set. -/
  finite : Fintype ground
  /-- The representing hyperedges. -/
  edges : Set (Finset ground)
  ne : ∅ ∉ edges
  /-- Map from the Kneser graph. -/
  forward : kneserGraph edges →g G
  /-- Map to the Kneser graph. -/
  backward : G →g kneserGraph edges

attribute [local instance] Representation.finite

/-- Deficit of the two-alternation number in a representation. -/
def Representation.deficit (A : Representation G) :=
  Fintype.card A.ground - alternationNumber 2 0 A.edges

/-- The altermatic number `ζ`, with the supremum over finite representations. -/
def altermatic (G : SimpleGraph V) : ℕ∞ :=
  ⨆ A : Representation G, (A.deficit : ℕ∞)

lemma altermatic_le (G : SimpleGraph V) : altermatic G ≤ G.chromaticNumber := by
  apply iSup_le
  intro A
  apply le_trans _ (chromaticNumber_mono_of_hom A.forward)
  rw [chromaticNumber_kneserGraph_eq_familyChromatic A.ne, ENat.natCast_le_natCast]
  have := card_le_mul_familyChromatic_add_alternationNumber (r := 2) le_rfl A.ne 0
  unfold Representation.deficit
  omega

variable {X Y : Type}

/-- The identity representation of a Kneser graph. -/
def identityRep [Fintype X] {F : Set (Finset X)} (ne : ∅ ∉ F) : Representation (kneserGraph F) :=
  ⟨X, inferInstance, F, ne, .id, .id⟩

lemma deficit_le [Fintype X] {F : Set (Finset X)} (ne : ∅ ∉ F) :
    ((Fintype.card X - alternationNumber 2 0 F : ℕ) : ℕ∞) ≤
      altermatic (kneserGraph F) :=
  le_iSup (fun A : Representation (kneserGraph F) => (A.deficit : ℕ∞)) (identityRep ne)

/-- Ground sets of a pair of representations. -/
def two (X Y : Type) : Bool → Type
  | false => X
  | true => Y

/-- Families of a pair of representations. -/
def both (A : Set (Finset X)) (B : Set (Finset Y)) : Families (two X Y)
  | false => A
  | true => B

lemma pair_adj {F : Set (Finset X)} {s t : F} (ne : ∅ ∉ F) (d : Disjoint s.val t.val) :
    (kneserGraph F).Adj s t := by
  refine ⟨?_, d⟩
  rintro rfl
  rw [disjoint_self] at d
  exact ne ((show s.val = ∅ from d) ▸ s.property)

lemma deficit_product (A : Representation G) (B : Representation H) :
    (min A.deficit B.deficit : ℕ) ≤ (tensor G H).chromaticNumber := by
  classical
  rw [le_chromaticNumber_iff_coloring]
  intro c col
  let Z := two A.ground B.ground
  let _ : ∀ i, Fintype (Z i) := fun i => by
    cases i
    · exact A.finite
    · exact B.finite
  let F := both A.edges B.edges
  let vertex (x : Tuple Z) (m : Member F x) : V × W :=
    (A.forward ⟨_, m false⟩, B.forward ⟨_, m true⟩)
  let f (x : Tuple Z) := if m : Member F x then (col (vertex x m)).val else 0
  have h : Proper 2 c F f := by
    refine ⟨fun x m => ?_, fun z mem dis => ?_⟩
    · rw [show f x = _ from dite_eq_left m]
      exact Fin.isLt _
    refine ⟨0, 1, ?_⟩
    have adj : (tensor G H).Adj (vertex _ (mem 0)) (vertex _ (mem 1)) :=
      ⟨A.forward.map_rel' (pair_adj A.ne (dis 0 1 (by decide) false)),
        B.forward.map_rel' (pair_adj B.ne (dis 0 1 (by decide) true))⟩
    unfold f
    rw [dite_eq_left (mem 0), dite_eq_left (mem 1)]
    exact fun e => col.valid adj (Fin.ext e)
  have ne (i : Bool) : ∅ ∉ F i := by cases i; exact A.ne; exact B.ne
  obtain ⟨i, le⟩ := h.alternation le_rfl ne
  cases i
  · exact (min_le_left _ _).trans (by simp only [Nat.reduceSub, one_mul] at le; exact le)
  · exact (min_le_right _ _).trans (by simp only [Nat.reduceSub, one_mul] at le; exact le)

/-- The altermatic lower bound of §3.2. -/
theorem altermatic_product (G : SimpleGraph V) (H : SimpleGraph W) :
    min (altermatic G) (altermatic H) ≤ (tensor G H).chromaticNumber := by
  by_contra! lt
  obtain ⟨l, r⟩ := lt_min_iff.mp lt
  obtain ⟨A, ha⟩ := lt_iSup_iff.mp l
  obtain ⟨B, hb⟩ := lt_iSup_iff.mp r
  have h := deficit_product A B
  rcases le_total A.deficit B.deficit with e | e
  · rw [min_eq_left e] at h
    exact ha.not_ge h
  · rw [min_eq_right e] at h
    exact hb.not_ge h

/-- Hedetniemi's equality for any two graphs attaining their altermatic bounds. -/
theorem tensor_chromatic (g : G.chromaticNumber = altermatic G)
    (h : H.chromaticNumber = altermatic H) :
    (tensor G H).chromaticNumber = min G.chromaticNumber H.chromaticNumber :=
  le_antisymm (tensor_upper _ _) (by rw [g, h]; exact altermatic_product G H)

end TopComb.KneserProducts
