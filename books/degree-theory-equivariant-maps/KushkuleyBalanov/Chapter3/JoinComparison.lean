module

public import KushkuleyBalanov.Chapter1.Join
public import KushkuleyBalanov.Chapter2.Section2

/-!
# Chapter 3, §3.1. The degree formula for a free normal sphere

Suppose the source is the join of two orthogonal spheres and the action on
the second sphere is free. Compare a map preserving the first sphere with
the join of its restriction and a normal sphere map. They agree wherever
the action is not free. The degree of the normal sphere map is the
coefficient multiplying the degree of the restriction in the comparison.

The first factor can itself carry a nontrivial action. When it is fixed
pointwise, the two degrees are the entries for the trivial subgroup and
the whole group in Theorem 3.1.
-/

@[expose] public section

noncomputable section

open Set Module TauCeti TopComb TopComb.Examples TopComb.EquivHopf TopComb.SphereJoin
open scoped Manifold ContDiff

namespace KushkuleyBalanov

variable {a b : ℕ} {G : Type*} [Group G]

local notation "R" n => (EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
local notation "O" n => HomologicalOrientation (Sphere n) (EuclideanSpace ℝ (Fin n)) n

/-- Inclusion of the first sphere in a join. The point on the other
sphere only supplies the collapsed coordinate. -/
def joinFace (a : ℕ) (y : Sphere b) : C(Sphere a, Sphere (a + b + 1)) :=
  ⟨fun x => SphereJoin.map (x, y, 0),
    (continuous_map a b).comp (continuous_id.prodMk continuous_const)⟩

theorem joinFace_injective (y : Sphere b) : Function.Injective (joinFace a y) := by
  intro x x' he
  exact (parameters_of_eq (p := (x, y, 0)) (q := (x', y, 0)) he).2.1 zero_lt_one

variable (τ : G →* R a) (σ : G →* R b) (ht : ∀ k v, ‖τ k v‖ = ‖v‖)
  (hs : ∀ k v, ‖σ k v‖ = ‖v‖)

local notation "A" => sphereActionHom (joinRepresentation τ σ) (norm_joinRepresentation τ σ ht hs)

theorem joinFace_equivariant (y : Sphere b) (k : G) (x : Sphere a) :
    A k (joinFace a y x) = joinFace a y (sphereActionHom τ ht k x) := by
  exact (sphereActionHom_join τ σ ht hs k x y 0).trans (SphereJoin.map_zero _ _ _ 0 rfl)

/-- Every point with nontrivial isotropy lies on the first sphere. -/
theorem nonfreeSet_subset_joinFace (hfree : ∀ k x, sphereActionHom σ hs k x = x → k = 1)
    (y : Sphere b) : nonfreeSet A ⊆ range (joinFace a y) := by
  rintro z ⟨k, hk, hz⟩
  obtain ⟨⟨x, w, t⟩, rfl⟩ := map_surjective a b z
  rw [sphereActionHom_join τ σ ht hs] at hz
  rcases t.property.1.eq_or_lt with ht | ht
  · rw [show t = 0 from Subtype.ext ht.symm]
    exact ⟨x, SphereJoin.map_zero x y w 0 rfl⟩
  exact (hk (hfree k w ((parameters_of_eq hz).2.2 ht))).elim

/-- The fixed sphere in the semifree case, in join coordinates. -/
theorem fixed_join_eq_range [Nontrivial G]
    (hfix : ∀ k x, sphereActionHom τ ht k x = x)
    (hfree : ∀ k x, sphereActionHom σ hs k x = x → k = 1) (y : Sphere b) :
    {z | ∀ k, A k z = z} = range (joinFace a y) := by
  ext z
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_ne (1 : G)
    exact nonfreeSet_subset_joinFace τ σ ht hs hfree y ⟨k, hk, h k⟩
  rintro ⟨x, rfl⟩ k
  rw [joinFace_equivariant τ σ ht hs, hfix]

variable (τ' : G →* R a) (σ' : G →* R b) (ht' : ∀ k v, ‖τ' k v‖ = ‖v‖)
  (hs' : ∀ k v, ‖σ' k v‖ = ‖v‖)
local notation "A'" => sphereActionHom (joinRepresentation τ' σ')
  (norm_joinRepresentation τ' σ' ht' hs')

/-- If a nonidentity element fixes the first factor and the target
normal action is free, the restriction to the first face exists and is unique. -/
theorem existsUnique_joinFace_restriction
    (hk : ∃ k ≠ (1 : G), ∀ x, sphereActionHom τ ht k x = x)
    (hfree' : ∀ k x, sphereActionHom σ' hs' k x = x → k = 1)
    (φ : C(Sphere (a + b + 1), Sphere (a + b + 1)))
    (hφ : ∀ k z, φ (A k z) = A' k (φ z)) (y : Sphere b) :
    ∃! f : C(Sphere a, Sphere a), ∀ x, φ (joinFace a y x) = joinFace a y (f x) := by
  obtain ⟨k, hk, hfix⟩ := hk
  have hr (x : Sphere a) : φ (joinFace a y x) ∈ range (joinFace a y) := by
    apply nonfreeSet_subset_joinFace τ' σ' ht' hs' hfree' y
    exact ⟨k, hk, by rw [← hφ, joinFace_equivariant τ σ ht hs, hfix]⟩
  choose f hf using hr
  have hc : Continuous f := by
    have he := (joinFace a y).continuous.isClosedEmbedding (joinFace_injective (a := a) y)
    refine he.isEmbedding.isInducing.continuous_iff.mpr ?_
    rw [show (joinFace a y) ∘ f = φ ∘ (joinFace a y) from funext hf]
    exact φ.continuous.comp (joinFace a y).continuous
  exact ⟨⟨f, hc⟩, fun x => (hf x).symm, fun g hg =>
    ContinuousMap.ext fun x => joinFace_injective y ((hg x).symm.trans (hf x).symm)⟩

variable (hfree : ∀ k x, sphereActionHom σ hs k x = x → k = 1)
  (f : C(Sphere a, Sphere a)) (u : C(Sphere b, Sphere b))
  (φ : C(Sphere (a + b + 1), Sphere (a + b + 1)))
  (hu : ∀ k w, u (sphereActionHom σ hs k w) = sphereActionHom σ' hs' k (u w))
  (hφ : ∀ k z, φ (sphereActionHom (joinRepresentation τ σ)
    (norm_joinRepresentation τ σ ht hs) k z) = sphereActionHom (joinRepresentation τ' σ')
      (norm_joinRepresentation τ' σ' ht' hs') k (φ z))
  (y : Sphere b) (hr : ∀ x, φ (joinFace a y x) = joinFace a y (f x))
  (ha : 0 < a) (hb : 0 < b) (o : O a) (p : O b) (q : O (a + b + 1))

include hfree hu hφ hr ha hb

/-- **Corollary 3.7**, the normal sphere comparison. The formula also
applies when the first factor has its own action, provided the map
preserves that factor. For an infinite compact Lie group it is an equality. -/
theorem corollary_3_7_join [TopologicalSpace G] [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    q.degree q finrank_euclideanSpace_fin φ ≡
      o.degree o finrank_euclideanSpace_fin f * p.degree p finrank_euclideanSpace_fin u
        [ZMOD (Nat.card G : ℤ)] := by
  have hf (k : G) (x : Sphere a) :
      f (sphereActionHom τ ht k x) = sphereActionHom τ' ht' k (f x) := by
    apply joinFace_injective y
    rw [← hr, ← joinFace_equivariant τ σ ht hs, hφ, hr,
      joinFace_equivariant τ' σ' ht' hs']
  have he := remark_1_2_equivariant f u τ σ ht hs τ' σ' ht' hs' hf hu
  have h : ∀ z ∈ nonfreeSet A, φ z = sphereJoinMap f u z := by
    intro z hz
    obtain ⟨x, rfl⟩ := nonfreeSet_subset_joinFace τ σ ht hs hfree y hz
    rw [hr]
    change SphereJoin.map (f x, y, 0) = sphereJoinMap f u (SphereJoin.map (x, y, 0))
    rw [sphereJoinMap_apply]
    exact SphereJoin.map_zero _ _ _ _ rfl
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (a + b + 1 + 1))) = a + b + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace (Sphere (a + b + 1)) :=
    BoundaryDegree.connectedSpace_sphere (m := a + b)
  rw [← remark_1_2 f u ha hb o p q]
  refine corollary_2_4 q finrank_euclideanSpace_fin q A (joinRepresentation τ' σ') φ
    (sphereJoinMap f u) (contMDiff_sphereActionHom (joinRepresentation τ σ)
      (norm_joinRepresentation τ σ ht hs)) (norm_joinRepresentation τ' σ' ht' hs')
    (fun k z => congrArg Subtype.val (hφ k z)) (fun k z => congrArg Subtype.val (he k z))
    (nonfreeSet_invariant A)
    (fun _ hz k hk => Classical.byContradiction fun hn => hz ⟨k, hn, hk⟩) ?_ hG
  exact ⟨φ.comp ⟨fun z => z.1.val, by fun_prop⟩,
    fun k x _ => congrArg Subtype.val (hφ k x), fun _ => rfl, fun x => h x x.2⟩

end KushkuleyBalanov
