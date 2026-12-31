module

public import TopComb.GraphPowers.Basic
public import TopComb.Hom.BoxComplexHomotopy

/-!
# The box complex of the right adjoint of a walk power

For a finite graph `G` the box complexes of `Ω_{2ℓ+1}(G)` and of `G` are `ℤ/2`-homotopy equivalent
(`nonempty_equivariantHomotopyEquiv_boxComplex_omegaGraph`). This is Theorem 1.1 of M. Wrochna,
*On inverse powers of graphs and topological implications of Hedetniemi's conjecture*.

The proof here does not use discrete Morse theory. The box complex is replaced by the poset of
complete bipartite subgraphs. The homomorphism `Ω_{2ℓ+3}(G) → Ω_{2ℓ+1}(G)` that forgets the last
set gives a monotone map of these posets, and the equivariant fiber lemma applies. Let `(𝒜, ℬ)` be
a complete bipartite subgraph of `Ω_{2ℓ+1}(G)`, let `T` be the union of the last sets of the
elements of `𝒜`, and `S` that of the elements of `ℬ`. Then `S` and `T` are completely joined. Let
`(P, Q)` be a complete bipartite subgraph of `Ω_{2ℓ+3}(G)` over a part of `(𝒜, ℬ)`. One can replace
the last sets `X` of the elements of `P` first by `X ∩ S` and then by `S`, and the last sets `Y` of
the elements of `Q` first by `Y ∩ T` and then by `T`. The union of the subgraphs before and after
each step is a complete bipartite subgraph. The result is contained in one subgraph, which does not
depend on `(P, Q)`. So the fiber is contractible (`contractibleSpace_fiber_trunc`).

## References

* M. Wrochna, *On inverse powers of graphs and topological implications of Hedetniemi's conjecture*,
  J. Combin. Theory Ser. B 139 (2019), arXiv:1712.03196, Theorem 1.1.
-/

@[expose] public section

noncomputable section

open Finset AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.GraphPowers

open Lovasz

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

/-! ### Zigzags of length five -/

/-- A zigzag `id ≤ f₁ ≥ f₂ ≤ f₃ ≥ f₄ ≤ const` of monotone self-maps of a poset makes its order
complex contractible. -/
theorem contractibleSpace_orderComplex_of_zigzag_five {P : Type*} [PartialOrder P]
    (f₁ f₂ f₃ f₄ : P →o P) (p₀ : P) (h₁ : OrderHom.id ≤ f₁) (h₂ : f₂ ≤ f₁) (h₃ : f₂ ≤ f₃)
    (h₄ : f₄ ≤ f₃) (h₅ : f₄ ≤ OrderHom.const P p₀) :
    ContractibleSpace (orderComplex P).Realization := by
  classical
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨AbstractSimplicialComplex.vertex (orderComplex P) p₀, ?_⟩
  have hid : ContinuousMap.id (orderComplex P).Realization =
      (orderComplexMap (OrderHom.id : P →o P)).realizationMap := by
    rw [orderComplexMap_id, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]
  have hconst : (orderComplexMap (OrderHom.const P p₀)).realizationMap =
      ContinuousMap.const (orderComplex P).Realization
        (AbstractSimplicialComplex.vertex (orderComplex P) p₀) := by
    refine ContinuousMap.ext fun x => Subtype.ext (Finsupp.ext fun p => ?_)
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap,
      ContinuousMap.const_apply, vertex_val]
    change Finsupp.mapDomain (fun _ : P ↦ p₀) x.1 p = Finsupp.single p₀ (1 : ℝ) p
    rw [Finsupp.mapDomain, Finsupp.sum, Finset.sum_apply']
    simp only [Finsupp.single_apply]
    by_cases hp : p₀ = p
    · subst hp
      simp only [ite_true]
      exact Realization.sum_eq_one _ x
    · simp [hp]
  rw [hid, ← hconst]
  have key {f g : P →o P} (h : f ≤ g) :=
    PaperLib.AbstractSimplicialComplex.orderComplexMap_homotopic_of_le h
  exact ((((key h₁).trans (key h₂).symm).trans (key h₃)).trans (key h₄).symm).trans (key h₅)

/-! ### Sequences with a prescribed last set -/

section Extend

variable {V : Type*} {r : V → V → Prop} {ℓ : ℕ}

open Classical in
/-- The sequence `(A₀, …, A_ℓ, X')`, where `X'` consists of the elements of `X` to which `A_ℓ` is
completely joined. -/
def extend (A : OmegaVert r ℓ) (X : Finset V) : OmegaVert r (ℓ + 1) where
  sets i := if i ≤ ℓ then A.sets i else
    if i = ℓ + 1 then X.filter fun x => ∀ a ∈ A.sets ℓ, r a x else ∅
  base := A.base
  sets_zero := by simp [A.sets_zero]
  sets_eq_empty i hi := by simp [show ¬ i ≤ ℓ by omega, show i ≠ ℓ + 1 by omega]
  joined i a ha b hb := by
    rcases lt_trichotomy i ℓ with h | rfl | h
    · rw [ite_eq_left (by omega)] at ha hb
      exact A.joined i a ha b hb
    · rw [ite_eq_left le_rfl] at ha
      rw [ite_eq_right (by omega), ite_eq_left rfl] at hb
      exact (mem_filter.mp hb).2 a ha
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hb
      exact absurd hb (notMem_empty b)

theorem extend_sets_of_le (A : OmegaVert r ℓ) (X : Finset V) {i : ℕ} (hi : i ≤ ℓ) :
    (extend A X).sets i = A.sets i := ite_eq_left hi

/-- The last set of `extend A X` is `X` if `X` is completely joined to `A_ℓ`. -/
theorem extend_sets_last {A : OmegaVert r ℓ} {X : Finset V}
    (h : ∀ a ∈ A.sets ℓ, ∀ x ∈ X, r a x) : (extend A X).sets (ℓ + 1) = X := by
  classical
  refine (ite_eq_right (by omega)).trans ((ite_eq_left rfl).trans ?_)
  exact filter_true_of_mem fun x hx a ha => h a ha x hx

@[simp] theorem truncVert_extend (A : OmegaVert r ℓ) (X : Finset V) :
    omegaRel.truncVert (extend A X) = A :=
  OmegaVert.ext fun i hi => by rw [omegaRel.truncVert_sets _ hi, extend_sets_of_le _ _ hi]

theorem extend_truncVert (A : OmegaVert r (ℓ + 1)) :
    extend (omegaRel.truncVert A) (A.sets (ℓ + 1)) = A := by
  refine OmegaVert.ext fun i hi => ?_
  rcases Nat.lt_or_eq_of_le hi with h | rfl
  · rw [extend_sets_of_le _ _ (by omega), omegaRel.truncVert_sets _ (by omega)]
  · refine extend_sets_last fun a ha x hx => A.joined ℓ a ?_ x hx
    rwa [omegaRel.truncVert_sets _ le_rfl] at ha

/-- A criterion for the adjacency of two sequences with prescribed last sets. -/
theorem omegaRel_extend {A B : OmegaVert r ℓ} (h : omegaRel r ℓ A B)
    {X Y : Finset V} (hX : ∀ a ∈ A.sets ℓ, ∀ x ∈ X, r a x) (hY : ∀ b ∈ B.sets ℓ, ∀ y ∈ Y, r b y)
    (hAY : A.sets ℓ ⊆ Y) (hBX : B.sets ℓ ⊆ X) (hXY : ∀ x ∈ X, ∀ y ∈ Y, r x y) :
    omegaRel r (ℓ + 1) (extend A X) (extend B Y) := by
  rw [omegaRel.succ_iff, truncVert_extend, truncVert_extend, extend_sets_last hX,
    extend_sets_last hY, extend_sets_of_le _ _ le_rfl, extend_sets_of_le _ _ le_rfl]
  exact ⟨h, hAY, hBX, hXY⟩

end Extend

/-! ### The fibers of the truncation -/

section Fiber

variable {V : Type*} {r : V → V → Prop} {ℓ : ℕ}

open Classical in
/-- The union of the last sets of finitely many sequences. -/
def lastUnion (𝒜 : Finset (OmegaVert r ℓ)) : Finset V := 𝒜.biUnion fun A => A.sets ℓ

theorem subset_lastUnion {𝒜 : Finset (OmegaVert r ℓ)} {A : OmegaVert r ℓ} (hA : A ∈ 𝒜) :
    A.sets ℓ ⊆ lastUnion 𝒜 := by
  classical
  exact subset_biUnion_of_mem (fun A : OmegaVert r ℓ => A.sets ℓ) hA

open Classical in
/-- The sequence `A` with its last set `X` replaced by `X ∩ S`. -/
def cutLast (S : Finset V) (A : OmegaVert r (ℓ + 1)) : OmegaVert r (ℓ + 1) :=
  extend (omegaRel.truncVert A) (A.sets (ℓ + 1) ∩ S)

/-- The sequence `A` with its last set replaced by `S`. -/
def setLast (S : Finset V) (A : OmegaVert r (ℓ + 1)) : OmegaVert r (ℓ + 1) :=
  extend (omegaRel.truncVert A) S

variable [Std.Symm r]

open Classical in
/-- **The fibers of the truncation are contractible.** Over every complete bipartite subgraph `q` of
`Ω_{2ℓ+1}(r)` the poset of the complete bipartite subgraphs of `Ω_{2ℓ+3}(r)` that are mapped into
`q` is contractible. -/
theorem contractibleSpace_fiber_trunc (q : bipCells (omegaRel r ℓ)) :
    ContractibleSpace (orderComplex {p : bipCells (omegaRel r (ℓ + 1)) //
      bipMap (omegaRel.trunc (r := r) (ℓ := ℓ)) p ≤ q}).Realization := by
  obtain ⟨⟨⟨𝒜, h𝒜⟩, ⟨ℬ, hℬ⟩⟩, hq⟩ := q
  replace hq : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, omegaRel r ℓ A B := hq
  set T := lastUnion 𝒜 with hT
  set S := lastUnion ℬ with hS
  have hTS : ∀ a ∈ T, ∀ b ∈ S, r a b := fun a ha b hb => by
    obtain ⟨A, hA, ha⟩ := mem_biUnion.mp ha
    obtain ⟨B, hB, hb⟩ := mem_biUnion.mp hb
    exact (hq A hA B hB).2 a ha b hb
  let F := {p : bipCells (omegaRel r (ℓ + 1)) //
    bipMap (omegaRel.trunc (r := r) (ℓ := ℓ)) p ≤ ⟨(⟨𝒜, h𝒜⟩, ⟨ℬ, hℬ⟩), hq⟩}
  have hF₁ (p : F) {A} (hA : A ∈ p.1.1.1.1) : omegaRel.truncVert A ∈ 𝒜 :=
    p.2.1 (mem_image_of_mem _ hA)
  have hF₂ (p : F) {B} (hB : B ∈ p.1.1.2.1) : omegaRel.truncVert B ∈ ℬ :=
    p.2.2 (mem_image_of_mem _ hB)
  -- the conditions on the last sets
  let good₁ (A : OmegaVert r ℓ) (X : Finset V) : Prop :=
    (∀ a ∈ A.sets ℓ, ∀ x ∈ X, r a x)
  have hS₁ {A} (hA : A ∈ 𝒜) : good₁ A S := fun a ha x hx => hTS a (subset_lastUnion hA ha) x hx
  have hT₁ {B} (hB : B ∈ ℬ) : good₁ B T := fun b hb x hx =>
    Std.Symm.symm _ _ (hTS x hx b (subset_lastUnion hB hb))
  have hlast (A : OmegaVert r (ℓ + 1)) : good₁ (omegaRel.truncVert A) (A.sets (ℓ + 1)) :=
    fun a ha x hx => A.joined ℓ a (by rwa [omegaRel.truncVert_sets _ le_rfl] at ha) x hx
  have hinter {A : OmegaVert r ℓ} {X : Finset V} (h : good₁ A X) (Z : Finset V) :
      good₁ A (X ∩ Z) := fun a ha x hx => h a ha x (mem_inter.mp hx).1
  -- the monotone maps
  let step (φ φ' ψ ψ' : OmegaVert r (ℓ + 1) → OmegaVert r (ℓ + 1))
      (hφ : ∀ A, omegaRel.truncVert (φ A) = omegaRel.truncVert A)
      (hφ' : ∀ A, omegaRel.truncVert (φ' A) = omegaRel.truncVert A)
      (hψ : ∀ A, omegaRel.truncVert (ψ A) = omegaRel.truncVert A)
      (hψ' : ∀ A, omegaRel.truncVert (ψ' A) = omegaRel.truncVert A)
      (h : ∀ A B, omegaRel r (ℓ + 1) A B → omegaRel.truncVert A ∈ 𝒜 →
        omegaRel.truncVert B ∈ ℬ → (omegaRel r (ℓ + 1) (φ A) (ψ B) ∧
          omegaRel r (ℓ + 1) (φ A) (ψ' B)) ∧ omegaRel r (ℓ + 1) (φ' A) (ψ B) ∧
          omegaRel r (ℓ + 1) (φ' A) (ψ' B)) : F →o F :=
    { toFun := fun p => ⟨⟨(⟨p.1.1.1.1.image φ ∪ p.1.1.1.1.image φ',
            (p.1.1.1.2.image φ).mono subset_union_left⟩,
          ⟨p.1.1.2.1.image ψ ∪ p.1.1.2.1.image ψ',
            (p.1.1.2.2.image ψ).mono subset_union_left⟩), fun A hA B hB => by
              rcases mem_union.mp hA with hA | hA <;> rcases mem_union.mp hB with hB | hB <;>
              obtain ⟨A, hA', rfl⟩ := mem_image.mp hA <;> obtain ⟨B, hB', rfl⟩ := mem_image.mp hB
              · exact (h A B (p.1.2 A hA' B hB') (hF₁ p hA') (hF₂ p hB')).1.1
              · exact (h A B (p.1.2 A hA' B hB') (hF₁ p hA') (hF₂ p hB')).1.2
              · exact (h A B (p.1.2 A hA' B hB') (hF₁ p hA') (hF₂ p hB')).2.1
              · exact (h A B (p.1.2 A hA' B hB') (hF₁ p hA') (hF₂ p hB')).2.2⟩, by
          refine ⟨fun A hA => ?_, fun B hB => ?_⟩
          · obtain ⟨_, h, rfl⟩ := mem_image.mp hA
            rcases mem_union.mp h with h | h <;> obtain ⟨A, hA', rfl⟩ := mem_image.mp h
            · exact (congrArg (· ∈ 𝒜) (hφ A)).mpr (hF₁ p hA')
            · exact (congrArg (· ∈ 𝒜) (hφ' A)).mpr (hF₁ p hA')
          · obtain ⟨_, h, rfl⟩ := mem_image.mp hB
            rcases mem_union.mp h with h | h <;> obtain ⟨B, hB', rfl⟩ := mem_image.mp h
            · exact (congrArg (· ∈ ℬ) (hψ B)).mpr (hF₂ p hB')
            · exact (congrArg (· ∈ ℬ) (hψ' B)).mpr (hF₂ p hB')⟩
      monotone' := fun p p' h =>
        ⟨union_subset_union (image_subset_image h.1) (image_subset_image h.1),
          union_subset_union (image_subset_image h.2) (image_subset_image h.2)⟩ }
  have hid (A : OmegaVert r (ℓ + 1)) : id A = extend (omegaRel.truncVert A) (A.sets (ℓ + 1)) :=
    (extend_truncVert A).symm
  have hcut (Z : Finset V) (A : OmegaVert r (ℓ + 1)) :
      omegaRel.truncVert (cutLast Z A) = omegaRel.truncVert A := truncVert_extend _ _
  have hset (Z : Finset V) (A : OmegaVert r (ℓ + 1)) :
      omegaRel.truncVert (setLast Z A) = omegaRel.truncVert A := truncVert_extend _ _
  have hdata {A B : OmegaVert r (ℓ + 1)} (h : omegaRel r (ℓ + 1) A B)
      (hA : omegaRel.truncVert A ∈ 𝒜) (hB : omegaRel.truncVert B ∈ ℬ) :
      ((omegaRel.truncVert A).sets ℓ ⊆ B.sets (ℓ + 1) ∧ (omegaRel.truncVert A).sets ℓ ⊆ T) ∧
      ((omegaRel.truncVert B).sets ℓ ⊆ A.sets (ℓ + 1) ∧ (omegaRel.truncVert B).sets ℓ ⊆ S) ∧
      ∀ a ∈ A.sets (ℓ + 1), ∀ b ∈ B.sets (ℓ + 1), r a b := by
    obtain ⟨-, h₁, h₂, h₃⟩ := omegaRel.succ_iff.mp h
    refine ⟨⟨?_, subset_lastUnion hA⟩, ⟨?_, subset_lastUnion hB⟩, h₃⟩ <;>
      rwa [omegaRel.truncVert_sets _ le_rfl]
  have hST : ∀ a ∈ S, ∀ b ∈ T, r a b := fun a ha b hb => Std.Symm.symm _ _ (hTS b hb a ha)
  let f₁ : F →o F := step id (cutLast S) id (cutLast T) (fun _ => rfl) (hcut S) (fun _ => rfl)
    (hcut T) fun A B h hA hB => by
      obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hdata h hA hB
      have h₀ := (omegaRel.succ_iff.mp h).1
      refine ⟨⟨h, ?_⟩, ?_, ?_⟩
      · rw [hid A]
        exact omegaRel_extend h₀ (hlast A) (hinter (hlast B) T) (subset_inter h₁ h₂) h₃
          fun x hx y hy => h₅ x hx y (mem_inter.mp hy).1
      · rw [hid B]
        exact omegaRel_extend h₀ (hinter (hlast A) S) (hlast B) h₁ (subset_inter h₃ h₄)
          fun x hx y hy => h₅ x (mem_inter.mp hx).1 y hy
      · exact omegaRel_extend h₀ (hinter (hlast A) S) (hinter (hlast B) T) (subset_inter h₁ h₂)
          (subset_inter h₃ h₄) fun x hx y hy => h₅ x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  let f₂ : F →o F := step (cutLast S) (cutLast S) (cutLast T) (cutLast T) (hcut S) (hcut S)
    (hcut T) (hcut T) fun A B h hA hB => by
      obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hdata h hA hB
      have h₀ := (omegaRel.succ_iff.mp h).1
      have := omegaRel_extend h₀ (hinter (hlast A) S) (hinter (hlast B) T) (subset_inter h₁ h₂)
          (subset_inter h₃ h₄) fun x hx y hy => h₅ x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
      exact ⟨⟨this, this⟩, this, this⟩
  let f₃ : F →o F := step (cutLast S) (setLast S) (cutLast T) (setLast T) (hcut S) (hset S)
    (hcut T) (hset T) fun A B h hA hB => by
      obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hdata h hA hB
      have h₀ := (omegaRel.succ_iff.mp h).1
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · exact omegaRel_extend h₀ (hinter (hlast A) S) (hinter (hlast B) T) (subset_inter h₁ h₂)
          (subset_inter h₃ h₄) fun x hx y hy => h₅ x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
      · exact omegaRel_extend h₀ (hinter (hlast A) S) (hT₁ hB) h₂ (subset_inter h₃ h₄)
          fun x hx y hy => hST x (mem_inter.mp hx).2 y hy
      · exact omegaRel_extend h₀ (hS₁ hA) (hinter (hlast B) T) (subset_inter h₁ h₂) h₄
          fun x hx y hy => hST x hx y (mem_inter.mp hy).2
      · exact omegaRel_extend h₀ (hS₁ hA) (hT₁ hB) h₂ h₄ hST
  let f₄ : F →o F := step (setLast S) (setLast S) (setLast T) (setLast T) (hset S) (hset S)
    (hset T) (hset T) fun A B h hA hB => by
      obtain ⟨⟨-, h₂⟩, ⟨-, h₄⟩, -⟩ := hdata h hA hB
      have := omegaRel_extend (omegaRel.succ_iff.mp h).1 (hS₁ hA) (hT₁ hB) h₂ h₄ hST
      exact ⟨⟨this, this⟩, this, this⟩
  let e : F := ⟨⟨(⟨𝒜.image (extend · S), h𝒜.image _⟩, ⟨ℬ.image (extend · T), hℬ.image _⟩),
      fun A hA B hB => by
        obtain ⟨A, hA', rfl⟩ := mem_image.mp hA
        obtain ⟨B, hB', rfl⟩ := mem_image.mp hB
        exact omegaRel_extend (hq A hA' B hB') (hS₁ hA') (hT₁ hB') (subset_lastUnion hA')
          (subset_lastUnion hB') hST⟩, by
      refine ⟨fun A hA => ?_, fun B hB => ?_⟩
      · obtain ⟨_, h, rfl⟩ := mem_image.mp hA
        obtain ⟨A, hA', rfl⟩ := mem_image.mp h
        exact (congrArg (· ∈ 𝒜) (truncVert_extend A S)).mpr hA'
      · obtain ⟨_, h, rfl⟩ := mem_image.mp hB
        obtain ⟨B, hB', rfl⟩ := mem_image.mp h
        exact (congrArg (· ∈ ℬ) (truncVert_extend B T)).mpr hB'⟩
  refine contractibleSpace_orderComplex_of_zigzag_five (P := F) f₁ f₂ f₃ f₄ e (fun p => ?_)
    (fun p => ?_) (fun p => ?_) (fun p => ?_) fun p => ?_
  · exact ⟨image_id.symm.subset.trans subset_union_left,
      image_id.symm.subset.trans subset_union_left⟩
  · exact ⟨union_subset subset_union_right subset_union_right,
      union_subset subset_union_right subset_union_right⟩
  · exact ⟨union_subset subset_union_left subset_union_left,
      union_subset subset_union_left subset_union_left⟩
  · exact ⟨union_subset subset_union_right subset_union_right,
      union_subset subset_union_right subset_union_right⟩
  · have h₁ : p.1.1.1.1.image (setLast S) ⊆ 𝒜.image (extend · S) := fun A hA => by
      obtain ⟨A, hA', rfl⟩ := mem_image.mp hA
      exact mem_image_of_mem (extend · S) (hF₁ p hA')
    have h₂ : p.1.1.2.1.image (setLast T) ⊆ ℬ.image (extend · T) := fun B hB => by
      obtain ⟨B, hB', rfl⟩ := mem_image.mp hB
      exact mem_image_of_mem (extend · T) (hF₂ p hB')
    exact ⟨union_subset h₁ h₁, union_subset h₂ h₂⟩

end Fiber

/-! ### The homotopy equivalence -/

section Equivalence

variable {V : Type} (G : SimpleGraph V)

/-- The map of the posets of complete bipartite subgraphs that is induced by a homomorphism commutes
with the exchange of the two sets. -/
theorem bipMap_smul {W : Type} [DecidableEq W] {H : SimpleGraph W} (f : G.Adj →r H.Adj) (g : ℤˣ)
    (p : bipCells G.Adj) : bipMap f (g • p) = g • bipMap f p := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [bip_neg_one_smul, bip_neg_one_smul]
    rfl

/-- The sequence `({v})`, a vertex of `Ω₁(r)`. -/
def singleVert (r : V → V → Prop) (v : V) : OmegaVert r 0 where
  sets i := if i = 0 then {v} else ∅
  base := v
  sets_zero := rfl
  sets_eq_empty i hi := ite_eq_right (by omega)
  joined i a _ b hb := absurd hb (by simp)

theorem singleVert_base {r : V → V → Prop} (A : OmegaVert r 0) : singleVert r A.base = A :=
  OmegaVert.ext fun i hi => by
    obtain rfl := Nat.le_zero.mp hi
    exact A.sets_zero.symm

theorem omegaRel_zero_iff {r : V → V → Prop} {A B : OmegaVert r 0} :
    omegaRel r 0 A B ↔ r A.base B.base := by
  simp [omegaRel, A.sets_zero, B.sets_zero]

/-- The graph `Ω₁(G)` is isomorphic to `G`. -/
def omegaGraphZeroIso : omegaGraph G 0 ≃g G where
  toFun := OmegaVert.base
  invFun := singleVert G.Adj
  left_inv := singleVert_base
  right_inv _ := rfl
  map_rel_iff' := omegaRel_zero_iff.symm

variable [Finite V]

open Classical in
/-- The poset of complete bipartite subgraphs of `Ω_{2ℓ+1}(G)` is `ℤ/2`-homotopy equivalent to
that of `G`. -/
theorem nonempty_equivariantHomotopyEquiv_bip_omegaGraph (ℓ : ℕ) :
    Nonempty (EquivariantHomotopyEquiv ℤˣ
      (orderComplex (bipCells (omegaGraph G ℓ).Adj)).Realization
      (orderComplex (bipCells G.Adj)).Realization) := by
  induction ℓ with
  | zero =>
    let f : (omegaGraph G 0).Adj →r G.Adj := ⟨OmegaVert.base, omegaRel_zero_iff.mp⟩
    refine nonempty_equivariantHomotopyEquiv_of_fiber_le (G := ℤˣ) eq_one_of_smul_bip_le
      (bipMap f) (bipMap_smul _ f) fun q => ?_
    refine Nerve.contractibleSpace_realization_orderComplex_of_forall_le
      ⟨⟨(q.1.1.image (singleVert G.Adj), q.1.2.image (singleVert G.Adj)), ?_⟩, ?_, ?_⟩ ?_
    · intro A hA B hB
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
      exact omegaRel_zero_iff.mpr (q.2 a ha b hb)
    · intro x hx
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
      exact ha
    · intro x hx
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
      exact ha
    · exact fun p => ⟨fun A hA => mem_image.mpr
          ⟨A.base, p.2.1 (mem_image_of_mem f hA), singleVert_base A⟩,
        fun A hA => mem_image.mpr ⟨A.base, p.2.2 (mem_image_of_mem f hA), singleVert_base A⟩⟩
  | succ ℓ ih =>
    obtain ⟨e₂⟩ := ih
    let f : (omegaGraph G (ℓ + 1)).Adj →r (omegaGraph G ℓ).Adj := omegaRel.trunc
    obtain ⟨e₁⟩ := nonempty_equivariantHomotopyEquiv_of_fiber_le (G := ℤˣ)
      eq_one_of_smul_bip_le (bipMap f) (bipMap_smul _ f)
      fun q => contractibleSpace_fiber_trunc (r := G.Adj) q
    exact ⟨e₁.trans e₂⟩

/-- **The box complex of `Ω_{2ℓ+1}(G)` is `ℤ/2`-homotopy equivalent to that of `G`** for every
finite graph `G`. This is Theorem 1.1 of M. Wrochna, *On inverse powers of graphs and topological
implications of Hedetniemi's conjecture*, arXiv:1712.03196. -/
theorem nonempty_equivariantHomotopyEquiv_boxComplex_omegaGraph (ℓ : ℕ) :
    Nonempty (EquivariantHomotopyEquiv ℤˣ (boxComplex (omegaGraph G ℓ)).Realization
      (boxComplex G).Realization) := by
  obtain ⟨e₁⟩ := nonempty_equivariantHomotopyEquiv_bip_boxComplex (omegaGraph G ℓ)
  obtain ⟨e₂⟩ := nonempty_equivariantHomotopyEquiv_bip_omegaGraph G ℓ
  obtain ⟨e₃⟩ := nonempty_equivariantHomotopyEquiv_bip_boxComplex G
  exact ⟨(e₁.symm.trans e₂).trans e₃⟩

end Equivalence

end TopComb.GraphPowers
