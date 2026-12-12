module

public import TopComb.Index.Sphere
public import TopComb.Prescribable.Complex
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Spaces of embeddings and almost-embeddings

The compact-open spaces and coordinate-reflection involutions of arXiv:2010.11996.
An embedding has its usual topological meaning; on compact domains this is equivalent
to continuous injectivity. Almost-embeddings separate points in disjoint simplicial faces.
The coindex formulations below express continuous families by joint evaluation maps.
-/

noncomputable section

open Topology

namespace TopComb.Embedding

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Reflection of the first `ℓ` coordinates, as in arXiv:2010.11996, Section 1. -/
def flipFirst (d ℓ : ℕ) : E d ≃L[ℝ] E d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 (fun i => if i.val < ℓ then -x i else x i)
      invFun := fun x => WithLp.toLp 2 (fun i => if i.val < ℓ then -x i else x i)
      left_inv := by
        intro x
        ext i
        dsimp
        split_ifs <;> simp
      right_inv := by
        intro x
        ext i
        dsimp
        split_ifs <;> simp
      map_add' := by
        intro x y
        ext i
        simp only [PiLp.add_apply]
        split_ifs <;> simp [add_comm]
      map_smul' := by
        intro a x
        ext i
        simp only [PiLp.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }

@[simp] theorem flipFirst_apply (d ℓ : ℕ) (x : E d) (i : Fin d) :
    flipFirst d ℓ x i = if i.val < ℓ then -x i else x i := rfl

@[simp] theorem flipFirst_flipFirst (d ℓ : ℕ) (x : E d) :
    flipFirst d ℓ (flipFirst d ℓ x) = x := by
  ext i
  simp only [flipFirst_apply]
  split_ifs <;> simp

@[simp] theorem flipFirst_all (d : ℕ) (x : E d) : flipFirst d d x = -x := by
  ext i
  simp [i.isLt]

/-- The space of topological embeddings, with the compact-open subspace topology. -/
def Emb (X : Type*) [TopologicalSpace X] (d : ℕ) : Set C(X, E d) :=
  {f | IsEmbedding f}

/-- The space of almost-embeddings of a simplicial complex: points supported on disjoint
faces have distinct images (arXiv:2010.11996, Section 1). -/
def AEmb {N : ℕ} (K : Cx N) (d : ℕ) : Set C(K.space, E d) :=
  {f | ∀ x y : K.space, Disjoint (supp x.val) (supp y.val) → f x ≠ f y}

instance cxSpaceLocallyCompact {N : ℕ} (K : Cx N) : LocallyCompactSpace K.space :=
  K.isClosed_space.locallyCompactSpace

instance cxSpaceCompact {N : ℕ} (K : Cx N) : CompactSpace K.space :=
  isCompact_iff_compactSpace.mp <|
    (isCompact_Simplex N).of_isClosed_subset K.isClosed_space
      (fun _ hx => ⟨hx.1, hx.2.1⟩)

/-- On compact domains the embedding condition is exactly injectivity. -/
theorem mem_emb_iff_injective {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {d : ℕ} (f : C(X, E d)) : f ∈ Emb X d ↔ Function.Injective f :=
  ⟨fun h => h.injective, fun h => (f.continuous.isClosedEmbedding h).isEmbedding⟩

/-- The coordinate-reflection involution on the embedding space. -/
def embFlip (X : Type*) [TopologicalSpace X] (d ℓ : ℕ) : Emb X d → Emb X d :=
  fun f => ⟨(⟨flipFirst d ℓ, (flipFirst d ℓ).continuous⟩ : C(E d, E d)).comp f.val,
    (flipFirst d ℓ).toHomeomorph.isEmbedding.comp f.property⟩

/-- The coordinate-reflection involution on the almost-embedding space. -/
def aembFlip {N : ℕ} (K : Cx N) (d ℓ : ℕ) : AEmb K d → AEmb K d :=
  fun f => ⟨(⟨flipFirst d ℓ, (flipFirst d ℓ).continuous⟩ : C(E d, E d)).comp f.val,
    fun x y hxy he => f.property x y hxy ((flipFirst d ℓ).injective he)⟩

@[simp] theorem embFlip_apply {X : Type*} [TopologicalSpace X] (d ℓ : ℕ)
    (f : Emb X d) (x : X) : (embFlip X d ℓ f).val x = flipFirst d ℓ (f.val x) := rfl

@[simp] theorem aembFlip_apply {N : ℕ} (K : Cx N) (d ℓ : ℕ)
    (f : AEmb K d) (x : K.space) : (aembFlip K d ℓ f).val x = flipFirst d ℓ (f.val x) := rfl

theorem continuous_embFlip (X : Type*) [TopologicalSpace X] (d ℓ : ℕ) :
    Continuous (embFlip X d ℓ) :=
  ((ContinuousMap.continuous_postcomp
    (⟨flipFirst d ℓ, (flipFirst d ℓ).continuous⟩ : C(E d, E d))).comp
      continuous_subtype_val).subtype_mk _

theorem continuous_aembFlip {N : ℕ} (K : Cx N) (d ℓ : ℕ) :
    Continuous (aembFlip K d ℓ) :=
  ((ContinuousMap.continuous_postcomp
    (⟨flipFirst d ℓ, (flipFirst d ℓ).continuous⟩ : C(E d, E d))).comp
      continuous_subtype_val).subtype_mk _

theorem embFlip_involutive (X : Type*) [TopologicalSpace X] (d ℓ : ℕ) :
    Function.Involutive (embFlip X d ℓ) := by
  intro f
  apply Subtype.ext
  ext x
  simp

theorem aembFlip_involutive {N : ℕ} (K : Cx N) (d ℓ : ℕ) :
    Function.Involutive (aembFlip K d ℓ) := by
  intro f
  apply Subtype.ext
  ext x
  simp

/-- Coindex of an embedding space in terms of a jointly continuous equivariant family.
This is the compact-open formulation used in arXiv:2010.11996. -/
theorem coindexGE_emb_iff {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {d ℓ m : ℕ} : CoindexGE (embFlip X d ℓ) m ↔
    ∃ F : C(Examples.Sphere m × X, E d),
      (∀ y x, F (-y, x) = flipFirst d ℓ (F (y, x))) ∧
      ∀ y, IsEmbedding (fun x => F (y, x)) := by
  constructor
  · rintro ⟨f, hf⟩
    let F : C(Examples.Sphere m × X, E d) :=
      ⟨fun z => (f z.1).val z.2, continuous_eval.comp
        (((continuous_subtype_val.comp f.continuous).comp continuous_fst).prodMk
          continuous_snd)⟩
    refine ⟨F, ?_, fun y => (f y).property⟩
    intro y x
    change (f (-y)).val x = _
    rw [hf]
    rfl
  · rintro ⟨F, ho, he⟩
    refine ⟨⟨fun y => ⟨F.curry y, he y⟩, F.curry.continuous.subtype_mk _⟩, ?_⟩
    intro y
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    exact ho y x

/-- Coindex of the almost-embedding space in terms of joint continuous evaluation. -/
theorem coindexGE_aemb_iff {N d ℓ m : ℕ} (K : Cx N) :
    CoindexGE (aembFlip K d ℓ) m ↔
    ∃ F : C(Examples.Sphere m × K.space, E d),
      (∀ y x, F (-y, x) = flipFirst d ℓ (F (y, x))) ∧
      ∀ y (x z : K.space), Disjoint (supp x.val) (supp z.val) → F (y, x) ≠ F (y, z) := by
  constructor
  · rintro ⟨f, hf⟩
    let F : C(Examples.Sphere m × K.space, E d) :=
      ⟨fun z => (f z.1).val z.2, continuous_eval.comp
        (((continuous_subtype_val.comp f.continuous).comp continuous_fst).prodMk
          continuous_snd)⟩
    refine ⟨F, ?_, fun y => (f y).property⟩
    intro y x
    change (f (-y)).val x = _
    rw [hf]
    rfl
  · rintro ⟨F, ho, he⟩
    refine ⟨⟨fun y => ⟨F.curry y, he y⟩, F.curry.continuous.subtype_mk _⟩, ?_⟩
    intro y
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    exact ho y x

/-- An embedding of a simplicial complex is an almost-embedding. -/
def embToAemb {N : ℕ} (K : Cx N) (d : ℕ) : Emb K.space d → AEmb K d := by
  intro f
  refine ⟨f.val, ?_⟩
  intro x y hxy he
  have h : x = y := f.property.injective he
  subst y
  obtain ⟨v, hv⟩ := supp_nonempty_of_mem_Simplex
    (show x.val ∈ Simplex N from ⟨x.property.1, x.property.2.1⟩)
  exact Finset.disjoint_left.mp hxy hv hv

theorem continuous_embToAemb {N : ℕ} (K : Cx N) (d : ℕ) :
    Continuous (embToAemb K d) := continuous_subtype_val.subtype_mk _

/-- The inclusion of embeddings into almost-embeddings preserves coindex. -/
theorem coindexGE_aemb_of_emb {N d ℓ m : ℕ} (K : Cx N)
    (h : CoindexGE (embFlip K.space d ℓ) m) : CoindexGE (aembFlip K d ℓ) m := by
  obtain ⟨f, hf⟩ := h
  refine ⟨⟨fun x => embToAemb K d (f x),
    (continuous_embToAemb K d).comp f.continuous⟩, ?_⟩
  intro x
  change embToAemb K d (f (-x)) = _
  rw [hf]
  rfl

end TopComb.Embedding
