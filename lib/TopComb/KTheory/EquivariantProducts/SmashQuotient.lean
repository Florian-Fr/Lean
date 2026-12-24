module

public import TopComb.EquivariantHomotopy.IndexedSpectra.PointedClasses
public import TopComb.KTheory.EquivariantThom.DegreeThom

/-!
# The K-groups of smash products

Let `A` and `B` be pointed compact Hausdorff `G`-spaces, for a finite group `G`. The quotient map
`A × B → A ∧ B` collapses the wedge `A × b₀ ∪ a₀ × B`, whose two parts are retracts of `A × B`.
Therefore the pullback `K̃_G(A ∧ B) → K_G(A × B)` is injective
(`TopComb.pull_smashQuot_injective`), and its image consists of the elements whose restrictions to
the two parts are zero (`TopComb.exists_pull_smashQuot_eq`).

The same situation is obtained after the smash product with a further space `T`
(`TopComb.RetractWedge.smashLeft`). This gives the injectivity of the pullbacks from the threefold
smash products to the threefold products.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV.10, p. 291, and G. Segal,
*Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set unitInterval

universe u v u₁ u₂ u₃ u₄

namespace TopComb

open BurnsideRing PointedGSpace

variable {G : Type u} [Group G]

namespace PointedGSpace

/-! ### Smash products of maps -/

section Maps

/-- The map `f ∧ g : A ∧ B → A' ∧ B'` of two pointed `G`-maps. -/
def smashHom {A A' : PointedGSpace.{u₁} G} {B B' : PointedGSpace.{u₂} G} (f : A ⟶ A')
    (g : B ⟶ B') : A.smash B ⟶ A'.smash B' :=
  (mapRight A' (map g)).comp (mapLeft B (map f))

theorem smashHom_smk {A A' : PointedGSpace.{u₁} G} {B B' : PointedGSpace.{u₂} G} (f : A ⟶ A')
    (g : B ⟶ B') (a : A) (b : B) :
    (map (smashHom f g)).1 (smk a b) = smk ((map f).1 a) ((map g).1 b) := rfl

/-- Two pointed `G`-maps on `A ∧ B` which agree on the points `a ∧ b` are equal. -/
theorem smash_morphism_ext {A : PointedGSpace.{u₁} G} {B : PointedGSpace.{u₂} G}
    {T : PointedGSpace.{max u₁ u₂} G} {f₀ f₁ : A.smash B ⟶ T}
    (h : ∀ a b, (map f₀).1 (smk a b) = (map f₁).1 (smk a b)) : f₀ = f₁ :=
  PointedGSpace.hom_ext h

theorem smashHom_comp {A A' A'' : PointedGSpace.{u₁} G} {B B' B'' : PointedGSpace.{u₂} G}
    (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    smashHom (f ≫ f') (g ≫ g') = smashHom f g ≫ smashHom f' g' := smash_morphism_ext fun _ _ ↦ rfl

theorem smashHom_id (A : PointedGSpace.{u₁} G) (B : PointedGSpace.{u₂} G) :
    smashHom (𝟙 A) (𝟙 B) = 𝟙 (A.smash B) := smash_morphism_ext fun _ _ ↦ rfl

theorem smashHom_constHom (T : PointedGSpace.{u₁} G) (A B : PointedGSpace.{u₂} G) :
    smashHom (𝟙 T) (constHom A B) = constHom _ _ := smash_morphism_ext fun t _ ↦ Smash.mk_right t

variable {A : PointedGSpace.{u₁} G} {B : PointedGSpace.{u₂} G}

theorem smk_eq_pt_iff {a : A} {b : B} : smk a b = (A.smash B).pt ↔ a = A.pt ∨ b = B.pt :=
  Collapse.mk_eq_pt_iff

theorem smk_eq_iff {a a' : A} {b b' : B} (ha : a ≠ A.pt) (hb : b ≠ B.pt) :
    smk a b = smk a' b' ↔ a = a' ∧ b = b' :=
  (Collapse.mk_eq_mk_iff fun h ↦ Or.elim h ha hb).trans Prod.mk_inj

theorem smk_surjective (z : A.smash B) : ∃ a b, smk a b = z := by
  induction z using Smash.mk_induction with
  | h a b => exact ⟨a, b, rfl⟩

variable (A B) in
/-- The exchange `A ∧ B → B ∧ A`. -/
def swapHom : A.smash B ⟶ B.smash A :=
  ⟨⟨Smash.liftMap A.smul_pt B.smul_pt (t₀ := (B.smash A).pt) (fun a b ↦ smk b a)
    (Collapse.continuous_mk.comp continuous_swap) (fun b ↦ Smash.mk_right b)
      (fun a ↦ Smash.mk_left a), fun g z ↦ by
    induction z using Smash.mk_induction with
    | h a b => rfl⟩, rfl⟩

theorem swapHom_smk (a : A) (b : B) : (map (swapHom A B)).1 (smk a b) = smk b a := rfl

variable (A B) in
theorem swapHom_comp_swapHom : swapHom A B ≫ swapHom B A = 𝟙 _ := smash_morphism_ext fun _ _ ↦ rfl

end Maps

/-! ### Compactness -/

section Compact

variable {A : PointedGSpace.{u₁} G} {B : PointedGSpace.{u₂} G}

/-- The smash product of two compact Hausdorff `G`-spaces is a compact Hausdorff `G`-space. -/
theorem IsCompactT2.smash (hA : IsCompactT2 A) (hB : IsCompactT2 B) :
    IsCompactT2 (A.smash B) where
  compactSpace :=
    have := hA.compactSpace
    have := hB.compactSpace
    have h : Function.Surjective fun p : A × B ↦ smk p.1 p.2 := fun z ↦
      let ⟨a, b, h⟩ := smk_surjective z
      ⟨(a, b), h⟩
    h.compactSpace Collapse.continuous_mk
  t2Space :=
    have := hA.t2Space
    have := hB.t2Space
    Smash.t2Space _ _
  continuousConstSMul := ⟨fun g ↦ by
    have := hA.continuousConstSMul
    have := hB.continuousConstSMul
    have h : Continuous fun p : Unit × A.smash B ↦ g • p.2 := by
      refine Smash.continuous_prod ?_
      have h1 : Continuous fun p : A × B ↦ (g • p.1, g • p.2) :=
        ((continuous_const_smul g).comp continuous_fst).prodMk
          ((continuous_const_smul g).comp continuous_snd)
      exact ((Collapse.continuous_mk.comp h1).comp continuous_snd).congr fun p ↦ rfl
    exact h.comp (continuous_const.prodMk continuous_id : Continuous fun z ↦ ((), z))⟩

variable (T : PointedGSpace.{u₁} G) {B Y Q : PointedGSpace.{u₂} G} {j : B ⟶ Y} {c : Y ⟶ Q}

theorem smashHom_injective (hj : Function.Injective (map j).1) :
    Function.Injective (map (smashHom (𝟙 T) j)).1 := by
  have hpt {t : T} {b : B} : smk t ((map j).1 b) = (T.smash Y).pt ↔ smk t b = (T.smash B).pt := by
    rw [smk_eq_pt_iff, smk_eq_pt_iff]
    exact or_congr_right ⟨fun h ↦ hj (h.trans (map j).2.symm),
      fun h ↦ (congrArg _ h).trans (map j).2⟩
  intro z z' h
  obtain ⟨t, b, rfl⟩ := smk_surjective z
  obtain ⟨t', b', rfl⟩ := smk_surjective z'
  change smk t ((map j).1 b) = smk t' ((map j).1 b') at h
  by_cases h1 : t = T.pt ∨ b = B.pt
  · have h2 := smk_eq_pt_iff.2 h1
    exact h2.trans (hpt.1 (h.symm.trans (hpt.2 h2))).symm
  · obtain ⟨h2, h3⟩ := not_or.1 h1
    obtain ⟨h4, h5⟩ := (smk_eq_iff h2 fun h6 ↦ h3 (hj (h6.trans (map j).2.symm))).1 h
    rw [h4, hj h5]

/-- The smash product of a closed embedding with a compact space is a closed embedding. -/
theorem isClosedEmbedding_smash (hT : IsCompactT2 T) (hB : IsCompactT2 B) (hY : IsCompactT2 Y)
    (hj : IsClosedEmbedding (map j).1) : IsClosedEmbedding (map (smashHom (𝟙 T) j)).1 :=
  have := (hT.smash hB).compactSpace
  have := (hT.smash hY).t2Space
  (map (smashHom (𝟙 T) j)).1.continuous.isClosedEmbedding (smashHom_injective T hj.injective)

/-- The smash product of the quotient map `Y → Y/B` with a compact space `T` is the quotient map of
`T ∧ B ⊆ T ∧ Y`. -/
theorem isCollapse_smash (hT : IsCompactT2 T) (hY : IsCompactT2 Y) (hQ : IsCompactT2 Q)
    (hc : IsCollapse (map c).1 (range (map j).1) Q.pt) :
    IsCollapse (map (smashHom (𝟙 T) c)).1 (range (map (smashHom (𝟙 T) j)).1) (T.smash Q).pt := by
  have := (hT.smash hY).compactSpace
  have := (hT.smash hQ).t2Space
  refine isCollapse_of_compact (map (smashHom (𝟙 T) c)).1.continuous (fun z ↦ ?_) ?_
    fun z z' h hz ↦ ?_
  · obtain ⟨t, q, rfl⟩ := smk_surjective z
    obtain ⟨y, rfl⟩ := hc.isQuotientMap.surjective q
    exact ⟨smk t y, rfl⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨t, b, rfl⟩ := smk_surjective z
    change smk t ((map c).1 ((map j).1 b)) = _
    rw [hc.map_eq _ ⟨b, rfl⟩]
    exact Smash.mk_right t
  · obtain ⟨t, y, rfl⟩ := smk_surjective z
    obtain ⟨t', y', rfl⟩ := smk_surjective z'
    have h1 : t ≠ T.pt := by
      rintro rfl
      exact hz ⟨(T.smash B).pt, (map (smashHom (𝟙 T) j)).2.trans (Smash.mk_left y).symm⟩
    have h2 : y ∉ range (map j).1 := by
      rintro ⟨b, rfl⟩
      exact hz ⟨smk t b, rfl⟩
    change smk t ((map c).1 y) = smk t' ((map c).1 y') at h
    obtain ⟨rfl, h3⟩ := (smk_eq_iff h1 (ne_pt_of_isCollapse hc h2)).1 h
    rcases hc.eq_of_map_eq _ _ h3 with rfl | h4
    · rfl
    · exact absurd h4.1 h2

end Compact

end PointedGSpace

/-! ### Wedges of retracts and smash products -/

section Wedge

variable [Finite G] {A B C M Q : PointedGSpace.{u₂} G} {i : A ⟶ C} {p : C ⟶ B} {s : B ⟶ C}
  {j : C ⟶ M} {c : M ⟶ Q} {r₁ : M ⟶ A} {r₂ : M ⟶ B}

omit [Finite G] in
theorem smashHom_id_comp (T : PointedGSpace.{u₁} G) {A B C : PointedGSpace.{u₂} G} (f : A ⟶ B)
    (g : B ⟶ C) : smashHom (𝟙 T) (f ≫ g) = smashHom (𝟙 T) f ≫ smashHom (𝟙 T) g :=
  smash_morphism_ext fun _ _ ↦ rfl

omit [Finite G] in
/-- The smash product of the data of a wedge of retracts with a compact space. -/
theorem RetractWedge.smashLeft (h : RetractWedge i p s j c r₁ r₂) {T : PointedGSpace.{u₁} G}
    (hT : IsCompactT2 T) : RetractWedge (smashHom (𝟙 T) i) (smashHom (𝟙 T) p) (smashHom (𝟙 T) s)
      (smashHom (𝟙 T) j) (smashHom (𝟙 T) c) (smashHom (𝟙 T) r₁) (smashHom (𝟙 T) r₂) where
  compactC := hT.smash h.compactC
  compactB := hT.smash h.compactB
  compactM := hT.smash h.compactM
  compactQ := hT.smash h.compactQ
  compactA := hT.smash h.compactA
  embedding_i := isClosedEmbedding_smash T hT h.compactA h.compactC h.embedding_i
  collapse_p := isCollapse_smash T hT h.compactC h.compactB h.collapse_p
  section_s := by rw [← smashHom_id_comp, h.section_s, smashHom_id]
  embedding_j := isClosedEmbedding_smash T hT h.compactC h.compactM h.embedding_j
  collapse_c := isCollapse_smash T hT h.compactM h.compactQ h.collapse_c
  retract_i := by rw [← smashHom_id_comp, ← smashHom_id_comp, h.retract_i, smashHom_id]
  retract_s := by rw [← smashHom_id_comp, ← smashHom_id_comp, h.retract_s, smashHom_id]
  const_i := by rw [← smashHom_id_comp, ← smashHom_id_comp, h.const_i, smashHom_constHom]
  const_s := by rw [← smashHom_id_comp, ← smashHom_id_comp, h.const_s, smashHom_constHom]

end Wedge

/-! ### The product of two spaces -/

namespace SmashQuotient

variable (A : PointedGSpace.{u₁} G) (B : PointedGSpace.{u₂} G)

/-- The product `A × B` as a pointed space. -/
def prod : PointedGSpace.{max u₁ u₂} G :=
  ⟨A × B, (A.pt, B.pt), fun g ↦ Prod.ext (A.smul_pt g) (B.smul_pt g)⟩

/-- A pointed space in a larger universe. -/
def lift (A : PointedGSpace.{u₁} G) : PointedGSpace.{max u₁ u₂} G :=
  ⟨ULift.{u₂} A, ULift.up A.pt, fun g ↦ congrArg ULift.up (A.smul_pt g)⟩

/-- The subset `A × b₀ ∪ a₀ × B` of `A × B`. -/
def wedgeSet : SubMulAction G (A × B) where
  carrier := {p | p.1 = A.pt ∨ p.2 = B.pt}
  smul_mem' g _ hp := hp.imp (fun h ↦ (congrArg (g • ·) h).trans (A.smul_pt g))
    fun h ↦ (congrArg (g • ·) h).trans (B.smul_pt g)

/-- The wedge `A × b₀ ∪ a₀ × B` as a pointed space. -/
def wedge : PointedGSpace.{max u₁ u₂} G :=
  ⟨wedgeSet A B, ⟨(A.pt, B.pt), .inl rfl⟩,
    fun g ↦ Subtype.ext (Prod.ext (A.smul_pt g) (B.smul_pt g))⟩

/-- The inclusion `B → A ∨ B`. -/
def inRight : lift.{u, u₂, u₁} B ⟶ wedge A B :=
  ⟨⟨⟨fun b ↦ ⟨(A.pt, b.down), .inl rfl⟩, (continuous_const.prodMk
    continuous_uliftDown).subtype_mk _⟩, fun g _ ↦ Subtype.ext (Prod.ext (A.smul_pt g).symm rfl)⟩,
      rfl⟩

/-- The inclusion `A → A ∨ B`. -/
def inLeft : lift.{u, u₁, u₂} A ⟶ wedge A B :=
  ⟨⟨⟨fun a ↦ ⟨(a.down, B.pt), .inr rfl⟩, (continuous_uliftDown.prodMk
    continuous_const).subtype_mk _⟩, fun g _ ↦ Subtype.ext (Prod.ext rfl (B.smul_pt g).symm)⟩,
      rfl⟩

/-- The projection `A ∨ B → A`. -/
def wedgeLeft : wedge A B ⟶ lift.{u, u₁, u₂} A :=
  ⟨⟨⟨fun p ↦ ULift.up p.1.1, continuous_uliftUp.comp
    (continuous_fst.comp continuous_subtype_val)⟩, fun _ _ ↦ rfl⟩, rfl⟩

/-- The inclusion of the wedge into the product. -/
def wedgeIncl : wedge A B ⟶ prod A B :=
  ⟨⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ ↦ rfl⟩, rfl⟩

/-- The quotient map `A × B → A ∧ B`. -/
def quot : prod A B ⟶ A.smash B :=
  ⟨⟨⟨fun p ↦ smk p.1 p.2, Collapse.continuous_mk⟩, fun _ _ ↦ rfl⟩, Smash.mk_right _⟩

/-- The projection `A × B → A`. -/
def prodLeft : prod A B ⟶ lift.{u, u₁, u₂} A :=
  ⟨⟨⟨fun p ↦ ULift.up p.1, continuous_uliftUp.comp continuous_fst⟩, fun _ _ ↦ rfl⟩, rfl⟩

/-- The projection `A × B → B`. -/
def prodRight : prod A B ⟶ lift.{u, u₂, u₁} B :=
  ⟨⟨⟨fun p ↦ ULift.up p.2, continuous_uliftUp.comp continuous_snd⟩, fun _ _ ↦ rfl⟩, rfl⟩

variable {A B}

theorem isCompactT2_lift (hA : IsCompactT2 A) : IsCompactT2 (lift.{u, u₁, u₂} A) where
  compactSpace :=
    have := hA.compactSpace
    inferInstanceAs (CompactSpace (ULift A))
  t2Space :=
    have := hA.t2Space
    inferInstanceAs (T2Space (ULift A))
  continuousConstSMul := ⟨fun g ↦
    have := hA.continuousConstSMul
    continuous_uliftUp.comp ((continuous_const_smul g).comp continuous_uliftDown)⟩

variable (hA : IsCompactT2 A) (hB : IsCompactT2 B)
include hA hB

theorem isCompactT2_prod : IsCompactT2 (prod A B) where
  compactSpace :=
    have := hA.compactSpace
    have := hB.compactSpace
    inferInstanceAs (CompactSpace (A × B))
  t2Space :=
    have := hA.t2Space
    have := hB.t2Space
    inferInstanceAs (T2Space (A × B))
  continuousConstSMul := ⟨fun g ↦
    have := hA.continuousConstSMul
    have := hB.continuousConstSMul
    ((continuous_const_smul g).comp continuous_fst).prodMk
      ((continuous_const_smul g).comp continuous_snd)⟩

theorem isClosed_wedgeSet : IsClosed (wedgeSet A B : Set (A × B)) :=
  have := hA.t2Space
  have := hB.t2Space
  (isClosed_singleton.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd)

theorem isCompactT2_wedge : IsCompactT2 (wedge A B) where
  compactSpace :=
    have : CompactSpace (A × B) := (isCompactT2_prod hA hB).compactSpace
    isCompact_iff_compactSpace.1 (isClosed_wedgeSet hA hB).isCompact
  t2Space :=
    have : T2Space (A × B) := (isCompactT2_prod hA hB).t2Space
    inferInstanceAs (T2Space (wedgeSet A B))
  continuousConstSMul := ⟨fun g ↦
    have := (isCompactT2_prod hA hB).continuousConstSMul
    ((continuous_const_smul (T := prod A B) g).comp continuous_subtype_val).subtype_mk _⟩

/-- The product `A × B` contains the wedge of the retracts `B` and `A` with the quotient `A ∧ B`. -/
theorem retractWedge : RetractWedge (inRight A B) (wedgeLeft A B) (inLeft A B) (wedgeIncl A B)
    (quot A B) (prodRight A B) (prodLeft A B) := by
  have hC := isCompactT2_wedge hA hB
  have hM := isCompactT2_prod hA hB
  have hQ := hA.smash hB
  have hA' := isCompactT2_lift.{u, u₁, u₂} hA
  have hB' := isCompactT2_lift.{u, u₂, u₁} hB
  have := hC.compactSpace
  have := hC.t2Space
  have := hM.compactSpace
  have := hM.t2Space
  have := hQ.t2Space
  have := hA'.t2Space
  have := hB'.compactSpace
  have hw : range (map (wedgeIncl A B)).1 = (wedgeSet A B : Set (A × B)) := Subtype.range_val
  refine ⟨hC, hA', hM, hQ, hB', ?_, ?_, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact (map (inRight A B)).1.continuous.isClosedEmbedding fun s s' h ↦
      ULift.down_injective (congrArg (fun p : wedge A B ↦ p.1.2) h)
  · refine isCollapse_of_compact (map (wedgeLeft A B)).1.continuous
      (fun a ↦ ⟨(map (inLeft A B)).1 a, rfl⟩) (by rintro _ ⟨s, rfl⟩; rfl) fun p p' h hp ↦ ?_
    replace h : p.1.1 = p'.1.1 := congrArg ULift.down h
    have hy : p.1.1 ≠ A.pt := fun hy ↦ hp ⟨ULift.up p.1.2, Subtype.ext (Prod.ext hy.symm rfl)⟩
    have h1 := p.2.resolve_left hy
    have h2 := p'.2.resolve_left fun h' ↦ hy (h.trans h')
    exact Subtype.ext (Prod.ext h (h1.trans h2.symm))
  · exact (isClosed_wedgeSet hA hB).isClosedEmbedding_subtypeVal
  · rw [hw]
    refine isCollapse_of_compact (map (quot A B)).1.continuous (fun z ↦ ?_) (fun p hp ↦ ?_)
      fun p p' h hp ↦ ?_
    · obtain ⟨a, b, rfl⟩ := smk_surjective z
      exact ⟨(a, b), rfl⟩
    · exact smk_eq_pt_iff.2 hp
    · obtain ⟨h1, h2⟩ := not_or.1 hp
      obtain ⟨h3, h4⟩ := (smk_eq_iff h1 h2).1 h
      exact Prod.ext h3 h4

end SmashQuotient

/-! ### Elements of the groups of smash products -/

section Elements

variable (A : PointedGSpace.{u₁} G) (B : PointedGSpace.{u₂} G)

/-- The quotient map `A × B → A ∧ B`. -/
def smashQuot : A × B →[G] A.smash B := ⟨fun p ↦ smk p.1 p.2, fun _ _ ↦ rfl⟩

theorem continuous_smashQuot : Continuous (smashQuot A B) := Collapse.continuous_mk

variable {A B} [Finite G] (hA : IsCompactT2 A) (hB : IsCompactT2 B)
include hA hB

/-- The pullback `K̃_G(A ∧ B) → K_G(A × B)` is injective. -/
theorem pull_smashQuot_injective {z z' : reducedContinuousK (A.smash B)}
    (h : pullContinuousK (smashQuot A B) (continuous_smashQuot A B) z.1 =
      pullContinuousK (smashQuot A B) (continuous_smashQuot A B) z'.1) : z = z' :=
  reducedKMap_injective_of_retracts (SmashQuotient.retractWedge hA hB) (Subtype.ext h)

/-- The image of the pullback `K̃_G(A ∧ B) → K_G(A × B)` consists of the elements whose restrictions
to `A × b₀` and to `a₀ × B` are zero. -/
theorem exists_pull_smashQuot_eq {w : ContinuousK G (A × B)}
    (h1 : pullContinuousK (⟨fun a ↦ (a, B.pt), fun g _ ↦ Prod.ext rfl (B.smul_pt g).symm⟩ :
      A →[G] A × B) (continuous_id.prodMk continuous_const) w = 0)
    (h2 : pullContinuousK (⟨fun b ↦ (A.pt, b), fun g _ ↦ Prod.ext (A.smul_pt g).symm rfl⟩ :
      B →[G] A × B) (continuous_const.prodMk continuous_id) w = 0) :
    ∃ z : reducedContinuousK (A.smash B),
      pullContinuousK (smashQuot A B) (continuous_smashQuot A B) z.1 = w := by
  have h3 : w ∈ reducedContinuousK (SmashQuotient.prod A B) := by
    refine mem_reducedContinuousK.2 ((pullContinuousK_comp (baseMap A) continuous_const
      (⟨fun a ↦ (a, B.pt), fun g _ ↦ Prod.ext rfl (B.smul_pt g).symm⟩ : A →[G] A × B)
        (continuous_id.prodMk continuous_const) w).trans ?_)
    rw [h1, map_zero]
  let l₁ : ULift.{u₁} B →[G] B := ⟨ULift.down, fun _ _ ↦ rfl⟩
  let l₂ : ULift.{u₂} A →[G] A := ⟨ULift.down, fun _ _ ↦ rfl⟩
  have h4 : reducedKMap (SmashQuotient.inRight A B ≫ SmashQuotient.wedgeIncl A B) ⟨w, h3⟩ = 0 :=
    Subtype.ext ((pullContinuousK_comp l₁ continuous_uliftDown _ _ w).trans
      ((congrArg _ h2).trans (map_zero _)))
  have h5 : reducedKMap (SmashQuotient.inLeft A B ≫ SmashQuotient.wedgeIncl A B) ⟨w, h3⟩ = 0 :=
    Subtype.ext ((pullContinuousK_comp l₂ continuous_uliftDown _ _ w).trans
      ((congrArg _ h1).trans (map_zero _)))
  obtain ⟨z, hz⟩ := exists_reducedKMap_eq_of_retracts (SmashQuotient.retractWedge hA hB) h4 h5
  exact ⟨z, congrArg Subtype.val hz⟩

variable {T : PointedGSpace.{u₃} G} (hT : IsCompactT2 T)
include hT

/-- The quotient map `T × (A × B) → T ∧ (A ∧ B)`. -/
def smashQuot₃ (T : PointedGSpace.{u₃} G) (A : PointedGSpace.{u₁} G) (B : PointedGSpace.{u₂} G) :
    T × (A × B) →[G] T.smash (A.smash B) := ⟨fun p ↦ smk p.1 (smk p.2.1 p.2.2), fun _ _ ↦ rfl⟩

omit [Finite G] hA hB hT in
theorem continuous_smashQuot₃ : Continuous (smashQuot₃ T A B) :=
  Collapse.continuous_mk.comp (continuous_fst.prodMk
    (Collapse.continuous_mk.comp continuous_snd))

/-- The pullback `K̃_G(T ∧ (A ∧ B)) → K_G(T × (A × B))` is injective. -/
theorem pull_smashQuot₃_injective {z z' : reducedContinuousK (T.smash (A.smash B))}
    (h : pullContinuousK (smashQuot₃ T A B) continuous_smashQuot₃ z.1 =
      pullContinuousK (smashQuot₃ T A B) continuous_smashQuot₃ z'.1) : z = z' := by
  refine reducedKMap_injective_of_retracts ((SmashQuotient.retractWedge hA hB).smashLeft hT) ?_
  refine pull_smashQuot_injective hT (SmashQuotient.isCompactT2_prod hA hB) ?_
  exact ((pullContinuousK_comp _ _ _ _ z.1).symm.trans h).trans (pullContinuousK_comp _ _ _ _ z'.1)

end Elements

end TopComb
