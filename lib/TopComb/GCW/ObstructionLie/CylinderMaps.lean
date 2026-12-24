module

public import TopComb.GCW.ObstructionLie.Suspension
public import TopComb.GCW.OrbitFunctor
public import TopComb.GCW.RealizationImage

/-!
# Maps on the relative cylinder and truncation for a topological group

Two geometric facts for the obstruction theory of a relative `G`-complex `(X, A)`, where `G` is any
topological group.

* Let the dimension of `(X, A)` be at most `n`. Two `G`-maps on `Xₙ` and a `G`-homotopy between
  their restrictions to `Xₙ₋₁` glue to a `G`-map on the skeleton of dimension `n` of the relative
  cylinder `(X, A) × (I, ∂I)`.
* The inclusion of the `n`-skeleton induces isomorphisms of the cellular chain groups up to degree
  `n`, and an injective map in equivariant cohomology in degree `n`.

T. tom Dieck, *Transformation Groups*, II(3.13)–(3.17).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology unitInterval

namespace TopComb.RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {C D : Set X} {K : RelGCWComplex.{0, 0} G C D}

namespace SkeletonGMap.BelowHomotopy

variable {Y : Type} [TopologicalSpace Y] [MulAction G Y] {n : ℕ}
  {a b : SkeletonGMap K (Y := Y) n}

/-- **Gluing on the relative cylinder.** The two ends and a homotopy on `Xₙ₋₁` define a `G`-map on
the skeleton of dimension `n` of the cylinder, for a complex of dimension at most `n`. -/
theorem exists_cylinderMap (k : a.BelowHomotopy b) (hX : C ⊆ K.skeletonLT (n + 1)) :
    ∃ f : SkeletonGMap K.cylinder (Y := Y) n, k.Traces f := by
  classical
  let S := K.cylinder.skeletonLT (n + 1)
  have hx (z : S) : z.1.2 ∈ K.skeletonLT (n + 1) :=
    hX (K.cylinder.skeletonLT_subset _ z.2)
  let H : S → Y := fun z ↦ if h : z.1.2 ∈ K.skeletonLT n then k.homotopy (z.1.1, ⟨z.1.2, h⟩)
    else if z.1.1 = 0 then a.toFun ⟨z.1.2, hx z⟩ else b.toFun ⟨z.1.2, hx z⟩
  have hl : ∀ (z : S) (h : z.1.2 ∈ K.skeletonLT n), H z = k.homotopy (z.1.1, ⟨z.1.2, h⟩) :=
    fun z h ↦ dite_eq_left h
  have h₀ : ∀ z : S, z.1.1 = 0 → H z = a.toFun ⟨z.1.2, hx z⟩ := by
    intro z e
    by_cases h : z.1.2 ∈ K.skeletonLT n
    · rw [hl z h, e]
      exact k.homotopy.map_zero_left _
    · simp only [H, h, ↓reduceDIte, e, ↓reduceIte]
  have h₁ : ∀ z : S, z.1.1 = 1 → H z = b.toFun ⟨z.1.2, hx z⟩ := by
    intro z e
    by_cases h : z.1.2 ∈ K.skeletonLT n
    · rw [hl z h, e]
      exact k.homotopy.map_one_left _
    · simp only [H, h, ↓reduceDIte, e, one_ne_zero, ↓reduceIte]
  have cz : Continuous fun z : S ↦ GCyl.homeomorphProd z.1 :=
    GCyl.homeomorphProd.continuous.comp continuous_subtype_val
  have ct : Continuous (fun z : S ↦ z.1.1) := continuous_fst.comp cz
  have cx : Continuous (fun z : S ↦ z.1.2) := continuous_snd.comp cz
  have cs : Continuous (fun z : S ↦ (⟨z.1.2, hx z⟩ : K.skeletonLT (n + 1))) := cx.subtype_mk _
  have hside : ContinuousOn H {z : S | z.1.2 ∈ K.skeletonLT n} := by
    apply continuousOn_iff_continuous_domRestrict.2
    exact (k.homotopy.continuous.comp
      (f := fun z : ↥{z : S | z.1.2 ∈ K.skeletonLT n} ↦
        (z.1.1.1, (⟨z.1.1.2, z.2⟩ : K.skeletonLT n)))
      ((ct.comp continuous_subtype_val).prodMk
        ((cx.comp continuous_subtype_val).subtype_mk _))).congr fun z ↦ (hl _ z.2).symm
  have cl (t : I) : IsClosed {z : S | z.1.1 = t} := isClosed_singleton.preimage ct
  have cq : IsClosed {z : S | z.1.2 ∈ K.skeletonLT n} := (K.isClosed_skeletonLT n).preimage cx
  have hbot : ContinuousOn H {z : S | z.1.1 = 0} :=
    (a.toFun.continuous.comp cs).continuousOn.congr h₀
  have htop : ContinuousOn H {z : S | z.1.1 = 1} :=
    (b.toFun.continuous.comp cs).continuousOn.congr h₁
  have hcase (z : S) : z.1.1 = 0 ∨ z.1.1 = 1 ∨ z.1.2 ∈ K.skeletonLT n := by
    rcases z.2 with (⟨h | h, -⟩ | h) | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (K.base_subset_skeletonLT n h)), .inr (.inr h)]
  have hc : Continuous H := continuousOn_univ.1
    ((hbot.union_of_isClosed (htop.union_of_isClosed hside (cl 1) cq)
      (cl 0) ((cl 1).union cq)).mono fun z _ ↦ hcase z)
  refine ⟨⟨⟨H, hc⟩, fun γ z ↦ ?_⟩, fun x ↦ h₀ _ rfl, fun x ↦ h₁ _ rfl, fun t x ↦ hl _ x.2⟩
  let w : S := ⟨γ • z.1, K.cylinder.smul_mem_skeletonLT γ z.2⟩
  change H w = γ • H z
  rcases hcase z with h | h | h
  · exact (h₀ w h).trans ((a.map_smul γ ⟨z.1.2, hx z⟩).trans (congrArg (γ • ·) (h₀ z h).symm))
  · exact (h₁ w h).trans ((b.map_smul γ ⟨z.1.2, hx z⟩).trans (congrArg (γ • ·) (h₁ z h).symm))
  · exact (hl w (K.smul_mem_skeletonLT γ h)).trans
      ((k.map_smul γ z.1.1 ⟨z.1.2, h⟩).trans (congrArg (γ • ·) (hl z h).symm))

end SkeletonGMap.BelowHomotopy

section Truncation

variable (K) (R : Type) [CommRing R] (N : Subgroup G) [N.Normal] [PathConnectedSpace N]

/-- The inverse of the inclusion of the skeletal pairs of the truncated complex. -/
def truncationInv {n j : ℕ} (h : j ≤ n) : K.filteredPair j ⟶ (K.truncated n).filteredPair j :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x ↦ ⟨x.1, K.skeletonLT_mono (Nat.succ_le_succ h) x.2, x.2⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨x.1, K.skeletonLT_mono (h.trans (Nat.le_succ n)) x.2, x.2⟩,
      by fun_prop⟩) rfl

/-- **Truncation.** The inclusion of the `n`-skeleton induces isomorphisms of the cellular chain
groups in degrees at most `n`. -/
theorem isIso_componentChainsMap_truncationMap {n j : ℕ} (h : j ≤ n) :
    IsIso (((K.truncationMap n).componentChainsMap R N).f j) := by
  let f := (K.truncationMap n).onFiltration j
  let g := K.truncationInv h
  have e₀ : f ≫ g = 𝟙 _ := TopPair.hom_ext_of_fst _ rfl
  have e₁ : g ≫ f = 𝟙 _ := TopPair.hom_ext_of_fst _ rfl
  have hi : IsIso f := ⟨g, e₀, e₁⟩
  apply (ConcreteCategory.isIso_iff_bijective _).2
  have := (TopPair.singularHomologyMapIso (ModuleCat.of R R) (asIso f) j).isIso_hom
  exact ConcreteCategory.bijective_of_isIso (TopPair.singularHomologyMap f (ModuleCat.of R R) j)

/-- Restriction to the skeleton of dimension `n + 1` is injective in degree `n + 1`. -/
theorem injective_componentCohomologyMap_truncationMap (M : Rep R (G ⧸ N)) (n : ℕ) :
    Function.Injective
      ((K.truncationMap (n + 1)).componentCohomologyMap R N M (n + 1)) := by
  let L := K.componentCochains R N M
  let L' := (K.truncated (n + 1)).componentCochains R N M
  let f := (K.truncationMap (n + 1)).componentCochainsMap R N M
  let g := (K.truncationMap (n + 1)).componentChainsMap R N
  have h₀ : IsIso (g.f n) := K.isIso_componentChainsMap_truncationMap R N (Nat.le_succ n)
  have h₁ : IsIso (g.f (n + 1)) := K.isIso_componentChainsMap_truncationMap R N (le_refl _)
  intro u v
  obtain ⟨z, rfl⟩ := L.moduleCat_homologyπ_surjective (n + 1) u
  obtain ⟨w, rfl⟩ := L.moduleCat_homologyπ_surjective (n + 1) v
  change HomologicalComplex.homologyMap f (n + 1) _ =
    HomologicalComplex.homologyMap f (n + 1) _ → _
  intro h
  have hn (x : L.cycles (n + 1)) : HomologicalComplex.homologyMap f (n + 1)
      (L.homologyπ (n + 1) x) = L'.homologyπ (n + 1) (HomologicalComplex.cyclesMap f _ x) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f (n + 1)) x
  erw [hn z, hn w, L'.moduleCat_homologyπ_eq_iff
      (CochainComplex.prev_nat_succ n), HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.moduleCat_iCycles_cyclesMap_apply] at h
  obtain ⟨b, hb⟩ := h
  change ((K.truncated (n + 1)).componentChains R N).X n ⟶ M at b
  change ((K.truncated (n + 1)).componentChains R N).d (n + 1) n ≫ b =
    g.f (n + 1) ≫ L.iCycles (n + 1) z - g.f (n + 1) ≫ L.iCycles (n + 1) w at hb
  refine (L.moduleCat_homologyπ_eq_iff (CochainComplex.prev_nat_succ n) z w).2
    ⟨inv (g.f n) ≫ b, ?_⟩
  change (K.componentChains R N).d (n + 1) n ≫ inv (g.f n) ≫ b =
    (L.iCycles (n + 1) z : (K.componentChains R N).X (n + 1) ⟶ M) - L.iCycles (n + 1) w
  erw [← cancel_epi (g.f (n + 1)), ← Category.assoc, g.comm, Category.assoc,
    IsIso.hom_inv_id_assoc, Preadditive.comp_sub]
  exact hb

/-- A cochain on the cylinder is a coboundary exactly when its pullback under the suspension is a
coboundary. -/
theorem coboundary_iff_componentSuspension {n : ℕ} {M : Rep R (G ⧸ N)}
    (u : (K.cylinder.componentChains R N).X (n + 2) ⟶ M) :
    (∃ v : (K.componentChains R N).X n ⟶ M, (K.componentChains R N).d (n + 1) n ≫ v =
      -((K.componentSuspensionIso R N (n + 1)).hom ≫ u)) ↔
    ∃ w : (K.cylinder.componentChains R N).X (n + 1) ⟶ M,
      (K.cylinder.componentChains R N).d (n + 2) (n + 1) ≫ w = u := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨(K.componentSuspensionIso R N n).inv ≫ v, ?_⟩
    rw [← cancel_epi (K.componentSuspensionIso R N (n + 1)).hom, ← Category.assoc,
      K.componentSuspensionIso_d, Preadditive.neg_comp, Category.assoc,
      Iso.hom_inv_id_assoc, hv, neg_neg]
  · rintro ⟨w, rfl⟩
    exact ⟨(K.componentSuspensionIso R N n).hom ≫ w, by
      rw [← Category.assoc (K.componentSuspensionIso R N (n + 1)).hom,
        K.componentSuspensionIso_d, Preadditive.neg_comp, neg_neg, Category.assoc]⟩

end Truncation

end TopComb.RelGCWComplex
