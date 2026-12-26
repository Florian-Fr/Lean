module

public import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.GroupTheory.Finiteness

@[expose] public section

/-!
# Finitely generated fundamental groups

`TopComb.FramedSurgery.fg_fundamentalGroup`: let `X` be a path connected, locally compact Hausdorff
space in which every point has a simply connected neighbourhood, and let the identity of `X` be
homotopic to a map with image in a compact set `K`. Then `π₁(X)` is finitely generated.

Cover `K` by the interiors of finitely many compact sets `K_j` with simply connected
neighbourhoods `V_j`. Paths in `V_j` give classes `c_j(p)` of paths from the base point to
`p ∈ V_j`, and the loops `c_j(p) c_k(p)⁻¹`, `p ∈ K_j ∩ K_k`, are finitely many, since they depend
only on the path component of `p` in the interior of `V_j ∩ V_k`. They generate, by the theorem of
Seifert and van Kampen for groupoids.
-/

noncomputable section

open Set Function Topology CategoryTheory

open FundamentalGroupoid (mk)

namespace TopComb.FramedSurgery

variable {X : Type} [TopologicalSpace X]

/-- The class of a path in the fundamental groupoid. -/
abbrev pathArrow {x y : X} (γ : Path x y) : mk x ⟶ mk y := Path.Homotopic.Quotient.mk γ

theorem groupoid_inv_conj {C : Type*} [Groupoid C] {o x y : C} (a : o ⟶ x) (f : x ⟶ y)
    (b : o ⟶ y) : inv (a ≫ f ≫ inv b) = b ≫ inv f ≫ inv a := by
  simp

theorem groupoid_conj_comp {C : Type*} [Groupoid C] {o x y z : C} (a : o ⟶ x) (f : x ⟶ y)
    (b : o ⟶ y) (g : y ⟶ z) (d : o ⟶ z) :
    (a ≫ f ≫ inv b) ≫ b ≫ g ≫ inv d = a ≫ (f ≫ g) ≫ inv d := by
  simp

/-- **Classes of paths to the points of a simply connected subset** `V` that are compatible with the
paths in `V`. -/
theorem exists_pathFrame [PathConnectedSpace X] (x₀ : X) {V : Set X} (hV : SimplyConnectedSpace V) :
    ∃ c : ∀ p : X, mk x₀ ⟶ mk p, ∀ (p q : X) (γ : Path p q), (∀ t, γ t ∈ V) →
      c p ≫ pathArrow γ = c q := by
  classical
  obtain ⟨v⟩ : Nonempty V := inferInstance
  let τ : Path x₀ (v : X) := PathConnectedSpace.somePath _ _
  let a : ∀ p : V, Path (v : X) (p : X) := fun p ↦
    (PathConnectedSpace.somePath v p).map continuous_subtype_val
  refine ⟨fun p ↦ if h : p ∈ V then pathArrow (τ.trans (a ⟨p, h⟩)) else
    pathArrow (PathConnectedSpace.somePath _ _), fun p q γ hγ ↦ ?_⟩
  have hp : p ∈ V := γ.source ▸ hγ 0
  have hq : q ∈ V := γ.target ▸ hγ 1
  beta_reduce
  rw [dite_eq_left hp, dite_eq_left hq]
  let γ' : Path (⟨p, hp⟩ : V) ⟨q, hq⟩ := γ.codRestrict (x := ⟨p, hp⟩) (y := ⟨q, hq⟩) hγ
  have h1 := (SimplyConnectedSpace.paths_homotopic
    ((PathConnectedSpace.somePath v ⟨p, hp⟩).trans γ')
    (PathConnectedSpace.somePath v ⟨q, hq⟩)).map (ContinuousMap.subtypeVal V)
  have h2 : (a ⟨p, hp⟩).trans γ = (((PathConnectedSpace.somePath v ⟨p, hp⟩).trans γ').map
      (ContinuousMap.subtypeVal V).continuous) := by
    rw [Path.map_trans]
    congr 1
    exact (Path.map_codRestrict (x := ⟨p, hp⟩) (y := ⟨q, hq⟩) γ hγ).symm
  change Path.Homotopic.Quotient.trans _ _ = _
  rw [← Path.Homotopic.Quotient.mk_trans]
  refine Path.Homotopic.Quotient.eq.2 ((Path.Homotopic.trans_assoc _ _ _).trans ?_)
  refine Path.Homotopic.hcomp (Path.Homotopic.refl _) ?_
  rw [h2]
  exact h1

/-- A locally constant function takes finitely many values on a compact set. -/
theorem finite_image_of_locally_constant {Z : Type*} {g : X → Z} {K : Set X} (hK : IsCompact K)
    (hg : ∀ p ∈ K, ∃ N ∈ 𝓝 p, ∀ q ∈ N, g q = g p) : (g '' K).Finite := by
  choose! N hN hNg using hg
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover N hN
  refine (t.finite_toSet.image g).subset ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (ht hq)
  exact ⟨p, hp, (hNg p (htK p hp) q hqp).symm⟩

/-- **Finitely generated fundamental groups.** Let `X` be a path connected, locally compact
Hausdorff space in which every point has a simply connected neighbourhood, and let the identity
of `X` be homotopic to a map with image in a compact set `K`. Then `π₁(X)` is finitely
generated. -/
theorem fg_fundamentalGroup [LocallyCompactSpace X] [T2Space X] [LocallyPathConnectedSpace X]
    [PathConnectedSpace X]
    (hs : ∀ x : X, ∃ V ∈ 𝓝 x, SimplyConnectedSpace V) {K : Set X}
    (hK : IsCompact K) {ρ : C(X, X)} (hρ : (ContinuousMap.id X).Homotopic ρ) (hρK : ∀ x, ρ x ∈ K)
    (x₀ : X) : Group.FG (FundamentalGroup X x₀) := by
  -- the cover
  choose V hVn hV using hs
  choose L hLn hLV hLc using fun x ↦ local_compact_nhds (interior_mem_nhds.2 (hVn x))
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x ↦ interior (L x))
    fun x _ ↦ interior_mem_nhds.2 (hLn x)
  choose c hc using fun x ↦ exists_pathFrame x₀ (hV x)
  -- the generators
  let ℓ : X → X → X → FundamentalGroup X x₀ := fun j k p ↦ .of (c j p ≫ inv (c k p))
  let G : Set (FundamentalGroup X x₀) := ⋃ j ∈ t, ⋃ k ∈ t, ℓ j k '' (L j ∩ L k)
  have hG : G.Finite := by
    refine t.finite_toSet.biUnion fun j _ ↦ t.finite_toSet.biUnion fun k _ ↦
      finite_image_of_locally_constant ((hLc j).inter (hLc k)) fun p hp ↦ ?_
    have ho : IsOpen (interior (V j) ∩ interior (V k)) := isOpen_interior.inter isOpen_interior
    have hpV : p ∈ interior (V j) ∩ interior (V k) := ⟨hLV j hp.1, hLV k hp.2⟩
    refine ⟨pathComponentIn (interior (V j) ∩ interior (V k)) p, (ho.pathComponentIn p).mem_nhds
      (mem_pathComponentIn_self hpV), fun q hq ↦ ?_⟩
    obtain ⟨γ, hγ⟩ : JoinedIn (interior (V j) ∩ interior (V k)) p q := hq
    change FundamentalGroup.fromArrow _ = FundamentalGroup.fromArrow _
    rw [← hc j p q γ fun s ↦ interior_subset (hγ s).1,
      ← hc k p q γ fun s ↦ interior_subset (hγ s).2, IsIso.inv_comp,
      Category.assoc, IsIso.hom_inv_id_assoc]
  let A : Subgroup (FundamentalGroup X x₀) := Subgroup.closure G
  have hAG : ∀ j ∈ t, ∀ k ∈ t, ∀ p ∈ L j, p ∈ L k → ℓ j k p ∈ A := fun j hj k hk p h₁ h₂ ↦
    Subgroup.subset_closure (mem_iUnion₂.2 ⟨j, hj, mem_iUnion₂.2 ⟨k, hk, p, ⟨h₁, h₂⟩, rfl⟩⟩)
  have hAc : ∀ f g : mk x₀ ⟶ mk x₀, FundamentalGroup.fromArrow f ∈ A →
      FundamentalGroup.fromArrow g ∈ A → FundamentalGroup.fromArrow (f ≫ g) ∈ A :=
    fun f g hf hg ↦ A.mul_mem hg hf
  have hAi : ∀ f : mk x₀ ⟶ mk x₀, FundamentalGroup.fromArrow f ∈ A →
      FundamentalGroup.fromArrow (inv f) ∈ A := fun f hf ↦ by
    have h1 := A.inv_mem hf
    rwa [show (FundamentalGroup.fromArrow f)⁻¹ = FundamentalGroup.fromArrow (inv f) from
      congrArg FundamentalGroup.fromArrow (Groupoid.inv_eq_inv f)] at h1
  -- the arrows of the fundamental groupoid of `K` that correspond to elements of `A`
  let F : FundamentalGroupoid K ⥤ FundamentalGroupoid X :=
    FundamentalGroupoid.map (ContinuousMap.subtypeVal K)
  have hcov : ∀ x : K, ∃ j ∈ t, (x : X) ∈ interior (L j) := fun x ↦ by
    simpa using ht x.2
  let conj : ∀ (j k p q : X), (mk p ⟶ mk q) → FundamentalGroup X x₀ := fun j k p q f ↦
    FundamentalGroup.fromArrow (c j p ≫ f ≫ inv (c k q))
  have hci : ∀ (j k p q : X) (f : mk p ⟶ mk q), conj j k p q f ∈ A →
      conj k j q p (inv f) ∈ A := fun j k p q f hf ↦ by
    have h3 := hAi _ hf
    rwa [groupoid_inv_conj] at h3
  have hcc : ∀ (j m k p q r : X) (f : mk p ⟶ mk q) (g : mk q ⟶ mk r), conj j m p q f ∈ A →
      conj m k q r g ∈ A → conj j k p r (f ≫ g) ∈ A := fun j m k p q r f g hf hg ↦ by
    have h3 := hAc _ _ hf hg
    rwa [groupoid_conj_comp] at h3
  let S : Subgroupoid (FundamentalGroupoid K) :=
    { arrows := fun a b ↦ {f | ∀ j ∈ t, ∀ k ∈ t, (a.as : X) ∈ L j → (b.as : X) ∈ L k →
        conj j k a.as b.as (F.map f) ∈ A}
      inv := fun {a b f} hf j hj k hk h₁ h₂ ↦ by
        have h4 : F.map (Groupoid.inv f) = inv (F.map f) := by
          rw [Groupoid.inv_eq_inv, F.map_inv]
        rw [h4]
        exact hci _ _ _ _ _ (hf k hk j hj h₂ h₁)
      mul := fun {a b d f} hf g hg j hj k hk h₁ h₂ ↦ by
        obtain ⟨m, hm, hbm⟩ := hcov b.as
        rw [F.map_comp]
        exact hcc _ _ _ _ _ _ _ _ (hf j hj m hm h₁ (interior_subset hbm))
          (hg m hm k hk (interior_subset hbm) h₂) }
  have hS : S = ⊤ := by
    let U : t → Set K := fun j ↦ Subtype.val ⁻¹' L j
    have h1 := TauCeti.FundamentalGroupoid.iSup_im_map_subtypeVal_eq_top (U := U) fun x ↦ by
      obtain ⟨j, hj, hx⟩ := hcov x
      exact ⟨⟨j, hj⟩, continuous_subtype_val.continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.1 hx)⟩
    rw [eq_top_iff, ← h1]
    refine iSup_le fun m ↦ (Subgroupoid.map_le_iff_le_comap _ _ _ _).2 ?_
    rintro ⟨⟨p⟩, ⟨q⟩, f⟩ -
    induction f using Path.Homotopic.Quotient.ind with | mk γ =>
    intro j hj k hk h₁ h₂
    let γ' : Path ((p : K) : X) ((q : K) : X) := (γ.map continuous_subtype_val).map
      continuous_subtype_val
    have h2 : c m p ≫ pathArrow γ' = c m q := hc m p q γ' fun s ↦
      interior_subset (hLV m (γ s).2)
    have h3 : (c j p ≫ inv (c m p)) ≫ c m q ≫ inv (c k q) =
        c j p ≫ pathArrow γ' ≫ inv (c k q) := by
      rw [← h2]
      simp
    have h4 := hAc _ _ (hAG j hj m m.2 p h₁ p.2) (hAG m m.2 k hk q q.2 h₂)
    rw [h3] at h4
    exact h4
  -- the loops of `X`
  obtain ⟨H⟩ := hρ
  obtain ⟨j, hj, hy⟩ := hcov ⟨ρ x₀, hρK x₀⟩
  let η : mk x₀ ⟶ mk (ρ x₀) := pathArrow (H.evalAt x₀)
  have key : ∀ p : Path x₀ x₀, FundamentalGroup.fromArrow
      ((c j (ρ x₀) ≫ inv η) ≫ pathArrow p ≫ inv (c j (ρ x₀) ≫ inv η)) ∈ A := fun p ↦ by
    have h1 : pathArrow p ≫ η = η ≫ pathArrow (p.map ρ.continuous) :=
      Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H p)
    let δ : Path (⟨ρ x₀, hρK x₀⟩ : K) ⟨ρ x₀, hρK x₀⟩ :=
      { toFun := fun s ↦ ⟨ρ (p s), hρK _⟩
        source' := Subtype.ext (congrArg ρ p.source)
        target' := Subtype.ext (congrArg ρ p.target) }
    have h2 : pathArrow δ ∈ S.arrows _ _ := by rw [hS]; trivial
    have h3 := h2 j hj j hj (interior_subset hy) (interior_subset hy)
    have h4 : (c j (ρ x₀) ≫ inv η) ≫ pathArrow p ≫ inv (c j (ρ x₀) ≫ inv η) =
        c j (ρ x₀) ≫ pathArrow (p.map ρ.continuous) ≫ inv (c j (ρ x₀)) := by
      rw [IsIso.inv_comp, IsIso.inv_inv, reassoc_of% h1]
      simp
    rw [h4]
    exact h3
  refine Group.fg_iff.2 ⟨G, eq_top_iff.2 fun q _ ↦ ?_, hG⟩
  let z := c j (ρ x₀) ≫ inv η
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (inv z ≫ q.asHom ≫ z)
  have h1 := key p
  rw [show pathArrow p = _ from hp, show z ≫ (inv z ≫ q.asHom ≫ z) ≫ inv z = q.asHom by simp] at h1
  exact h1

end TopComb.FramedSurgery
