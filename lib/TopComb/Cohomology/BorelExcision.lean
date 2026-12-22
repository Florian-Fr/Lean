module

public import TopComb.Cohomology.ElementaryRelative
public import TauCeti.AlgebraicTopology.Cohomology.Excision

/-!
# Excision for Borel pairs

Removing an invariant closed set contained in an invariant open subspace
preserves relative Borel cohomology. This is the unlocalized isomorphism
underlying tom Dieck, *Transformation Groups*, III.(3.7).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti AlgebraicTopology Topology Set

namespace TopComb.PairLocalization

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (V D : SubMulAction G X)

/-- The trace of `D` on `V`. -/
def trace : SubMulAction G V where
  carrier := Subtype.val ⁻¹' (D : Set X)
  smul_mem' g _ hx := D.smul_mem g hx

/-- Inclusion on the Borel pairs `(D,D ∩ V) → (X,V)`. -/
abbrev restriction := incl V D (trace V D) (fun _ hx => hx)

theorem preimage (x : (subpair V D (trace V D) (fun _ hx => hx)).fst)
    (hx : TopPair.Hom.fst (restriction V D) x ∈ range (borelPair V).map) :
    x ∈ range (subpair V D (trace V D) (fun _ hx => hx)).map := by
  change borelMap (Volovikov.subMulActionIncl D) x ∈
    range (borelMap (Volovikov.subMulActionIncl V)) at hx
  change x ∈ range (borelMap (nested V D (trace V D) (fun _ hx => hx)))
  obtain ⟨⟨e, y⟩, rfl⟩ := borelMk_surjective x
  obtain ⟨z, hz⟩ := hx
  obtain ⟨⟨e', v⟩, rfl⟩ := borelMk_surjective z
  simp only [borelMap_mk, Volovikov.subMulActionIncl_apply, borelMk_eq_borelMk_iff] at hz
  obtain ⟨g, -, hg⟩ := hz
  have hy : y.val ∈ V := by
    rw [← inv_smul_smul g y.val, hg]
    exact V.smul_mem _ v.property
  exact ⟨borelMk G e ⟨⟨y, hy⟩, y.property⟩, by rw [borelMap_mk]; rfl⟩

variable {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C)

/-- Singular excision for the Borel construction of an invariant open cover. -/
theorem excision_cover (hV : IsOpen (V : Set X)) (hD : IsOpen (D : Set X))
    (h : ∀ x, x ∈ V ∨ x ∈ D) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (restriction V D) n) := by
  let F := fun i : Bool => if i then V else D
  let U := fun i : Bool => range (borelMap (Volovikov.subMulActionIncl (F i)))
  refine TopPair.isIso_singularCohomologyMap_of_open_cover (restriction V D)
    (isEmbedding_borelMap_subMulActionIncl D) (preimage V D) U ?_ ?_ ?_ n
  · intro i
    exact (Volovikov.isOpenEmbedding_borelMap_subMulActionIncl (F i)
      (by cases i; exact hD; exact hV)).isOpen_range
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
    rcases h x with hx | hx
    · exact mem_iUnion.mpr ⟨true, borelMk G e ⟨x, hx⟩, by simp⟩
    · exact mem_iUnion.mpr ⟨false, borelMk G e ⟨x, hx⟩, by simp⟩
  · rintro (_ | _)
    · exact Or.inr Subset.rfl
    · exact Or.inl Subset.rfl

/-- Removing a closed invariant subset of an open invariant subspace. -/
theorem excision {A : SubMulAction G X} (hV : IsOpen (V : Set X)) (hA : IsClosed (A : Set X))
    (hAV : A ≤ V) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (restriction V (subMulActionCompl A)) n) :=
  excision_cover V _ R k M hV hA.isOpen_compl
    (fun x => (em (x ∈ A)).imp (fun hx => hAV hx) id) n

end TopComb.PairLocalization
