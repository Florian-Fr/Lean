module

public import TopComb.GCW.Extension

/-!
# Cellular approximation and the equivariant Whitehead theorem

T. tom Dieck, *Transformation Groups*, Section II.2, for a topological group `G`:

* **ν-equivalences** (p. 106): for `ν` assigning to each subgroup a connectivity in `ℕ∞`, a
  `G`-map `f : Y → Z` is a `ν`-equivalence (`TopComb.IsNuEquivalence`) if each
  `f^H : Y^H → Z^H`, `H` closed, is `ν(H)`-connected in the sense of homotopy groups
  (TauCeti's `ContinuousMap.IsNConnected`, the characterization on p. 104); the cellular dimension
  `Dim(X, A) ≤ ν` (`TopComb.RelGCWComplex.DimLE`) says that the points of the open `n`-cells have
  isotropy groups `H` with `n ≤ ν(H)`.
* **(2.5)** `TopComb.RelGCWComplex.exists_extend_lift_of_isNuEquivalence`: the relative lifting
  through a `ν`-equivalence for `Dim(X, A) ≤ ν`;
* **(2.1)** `TopComb.RelGCWComplex.exists_cellular_homotopy`: equivariant cellular approximation;
* **(2.6)**, **(2.7)**: in `TopComb.GCW.WhiteheadSets`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

universe u v w

variable {G : Type v} [Group G] {Y Z : Type*} [MulAction G Y] [MulAction G Z]
  [TopologicalSpace Y] [TopologicalSpace Z]

/-- The disk lifting property is invariant under homeomorphisms of the source and the target. -/
theorem HasDiskLifting.homeomorph_comp {Y' Z' : Type*} [TopologicalSpace Y'] [TopologicalSpace Z']
    {f : C(Y, Z)} {q : ℕ} (hf : HasDiskLifting f q) (e₁ : Y' ≃ₜ Y) (e₂ : Z ≃ₜ Z') :
    HasDiskLifting ((e₂ : C(Z, Z')).comp (f.comp (e₁ : C(Y', Y)))) q := by
  intro a b hab
  obtain ⟨a', ha', L, hL0, hL1, hLs⟩ := hf ((e₁ : C(Y', Y)).comp a)
    ((e₂.symm : C(Z', Z)).comp b) fun x ↦ by simp [hab x]
  refine ⟨(e₁.symm : C(Y, Y')).comp a', fun x ↦ by simp [ha' x],
    (e₂ : C(Z, Z')).comp L, fun x ↦ by simp [hL0 x], fun x ↦ by simp [hL1 x],
    fun t x ↦ by simp [hLs t x]⟩

/-- The map `f^H : Y^H → Z^H` of fixed point sets induced by a `G`-map `f`. -/
def fixedSetMap (f : C(Y, Z)) (hfG : ∀ (g : G) y, f (g • y) = g • f y) (K : Subgroup G) :
    C(↥(MulAction.fixedPoints K Y), ↥(MulAction.fixedPoints K Z)) :=
  ⟨fun y ↦ ⟨f y, fun k ↦ by
    change (k : G) • f y = f y
    rw [← hfG]
    exact congrArg f (y.2 k)⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem fixedRestrict_univ (f : C(Y, Z)) (hfG : ∀ (g : G) y, f (g • y) = g • f y)
    (K : Subgroup G) :
    fixedRestrict f hfG univ K = ((Homeomorph.refl _ : _ ≃ₜ ↥(MulAction.fixedPoints K Z)) :
      C(_, _)).comp ((fixedSetMap f hfG K).comp
        (Homeomorph.setCongr (univ_inter (MulAction.fixedPoints K Y)) :
          C(↥(univ ∩ MulAction.fixedPoints K Y), ↥(MulAction.fixedPoints K Y)))) :=
  rfl

variable [TopologicalSpace G]

/-- A `G`-map `f : Y → Z` is a **`ν`-equivalence** (tom Dieck, p. 106) if for every closed
subgroup `H` the map `f^H : Y^H → Z^H` is `ν(H)`-connected (`n`-connected for every `n ≤ ν(H)`). -/
def IsNuEquivalence (f : C(Y, Z)) (hfG : ∀ (g : G) y, f (g • y) = g • f y)
    (ν : Subgroup G → ℕ∞) : Prop :=
  ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ m : ℕ, (m : ℕ∞) ≤ ν H →
    (fixedSetMap f hfG H).IsNConnected m

namespace RelGCWComplex

variable {X : Type u} [TopologicalSpace X] [MulAction G X] {C D : Set X}
  (K : RelGCWComplex G C D)

/-- The cellular dimension `Dim(C, D) ≤ ν` (tom Dieck, p. 106): every point of an open `n`-cell has
an isotropy group `H` with `n ≤ ν(H)`. -/
def DimLE (ν : Subgroup G → ℕ∞) : Prop :=
  ∀ n, ∀ x ∈ K.skeletonLT (n + 1), x ∉ K.skeletonLT n → (n : ℕ∞) ≤ ν (MulAction.stabilizer G x)

/-- The cellular dimension `Dim(C, D) < ν`: every point of an open `n`-cell has an isotropy group
`H` with `n < ν(H)`. -/
def DimLT (ν : Subgroup G → ℕ∞) : Prop :=
  ∀ n, ∀ x ∈ K.skeletonLT (n + 1), x ∉ K.skeletonLT n → (n : ℕ∞) < ν (MulAction.stabilizer G x)

/-- The isotropy group of the centre of a cell is the isotropy group of the cell. -/
theorem stabilizer_charMap_center (n : ℕ) (j : K.cell n) :
    MulAction.stabilizer G (K.charMap n j (CubeDisk.center n)) = K.isotropy n j := by
  ext g
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro hg
    have h := (K.cells n).injective (g := g) (g' := 1) (x := CubeDisk.center n)
      (x' := CubeDisk.center n) (by simp) (by simp) (by rwa [one_smul])
    simpa using (K.isotropy n j).inv_mem h.2.2
  · exact fun hg ↦ (K.cells n).smul_charMap j g hg _

theorem charMap_center_mem (n : ℕ) (j : K.cell n) :
    K.charMap n j (CubeDisk.center n) ∈ K.skeletonLT (n + 1) ∧
      K.charMap n j (CubeDisk.center n) ∉ K.skeletonLT n :=
  ⟨(K.cells n).charMap_mem j _, (K.cells n).charMap_notMem_base j _ (by simp)⟩

variable {K} in
theorem DimLE.le_isotropy {ν : Subgroup G → ℕ∞} (h : K.DimLE ν) (n : ℕ) (j : K.cell n) :
    (n : ℕ∞) ≤ ν (K.isotropy n j) := by
  rw [← K.stabilizer_charMap_center]
  exact h n _ (K.charMap_center_mem n j).1 (K.charMap_center_mem n j).2

variable {K} in
theorem DimLT.lt_isotropy {ν : Subgroup G → ℕ∞} (h : K.DimLT ν) (n : ℕ) (j : K.cell n) :
    (n : ℕ∞) < ν (K.isotropy n j) := by
  rw [← K.stabilizer_charMap_center]
  exact h n _ (K.charMap_center_mem n j).1 (K.charMap_center_mem n j).2

variable {K} in
theorem DimLT.dimLE {ν : Subgroup G → ℕ∞} (h : K.DimLT ν) : K.DimLE ν :=
  fun n x hx hx' ↦ (h n x hx hx').le

variable [ContinuousSMul G X] [ContinuousSMul G Y] [ContinuousSMul G Z]

/-- **tom Dieck II(2.5).** Let `(C, D)` be a relative `G`-complex with `Dim(C, D) ≤ ν` and
`f : Y → Z` a `ν`-equivalence. A `G`-homotopy `h` on `C × 0 ∪ D × I` and a `G`-map `κ : D → Y`
with `f ∘ κ = h(·, 1)` on `D` extend to a `G`-homotopy `H` on `C × I` and a `G`-map
`L : C → Y` with `f ∘ L = H(·, 1)`. (Homotopies are parametrized as `I × X`.) -/
theorem exists_extend_lift_of_isNuEquivalence {ν : Subgroup G → ℕ∞} (hdim : K.DimLE ν)
    (f : C(Y, Z)) (hfG : ∀ (g : G) y, f (g • y) = g • f y) (hf : IsNuEquivalence f hfG ν)
    (h : I × X → Z) (hh : ContinuousOn h ({0} ×ˢ C ∪ univ ×ˢ D))
    (hhG : ∀ (g : G) t x, (t, x) ∈ ({0} ×ˢ C ∪ univ ×ˢ D : Set (I × X)) →
      h (t, g • x) = g • h (t, x))
    (κ : X → Y) (hκ : ContinuousOn κ D) (hκG : ∀ (g : G), ∀ a ∈ D, κ (g • a) = g • κ a)
    (hfκ : ∀ a ∈ D, f (κ a) = h (1, a)) :
    ∃ H : I × X → Z, ∃ L : X → Y, ContinuousOn H (univ ×ˢ C) ∧
      (∀ (g : G) t, ∀ x ∈ C, H (t, g • x) = g • H (t, x)) ∧
      (∀ p ∈ ({0} ×ˢ C ∪ univ ×ˢ D : Set (I × X)), H p = h p) ∧
      ContinuousOn L C ∧ (∀ (g : G), ∀ x ∈ C, L (g • x) = g • L x) ∧ (∀ a ∈ D, L a = κ a) ∧
      ∀ x ∈ C, f (L x) = H (1, x) := by
  obtain ⟨H, L, h1, h2, h3, h4, h5, h6, -, h8⟩ := K.exists_extend_lift f hfG (S := fun _ ↦ univ)
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ mem_univ _) (fun n j ↦ by
      rw [fixedRestrict_univ]
      exact ((hf _ ((K.cells n).isClosed_isotropy j) n (hdim.le_isotropy n j)).hasDiskLifting
        le_rfl).homeomorph_comp _ _)
    h hh hhG κ hκ hκG (fun _ _ ↦ mem_univ _) hfκ
  exact ⟨H, L, h1, h2, h3, h4, h5, h6, h8⟩

variable [IsTopologicalGroup G] in
/-- **tom Dieck II(2.1): equivariant cellular approximation.** A `G`-map `f : X → Y` from a
`G`-complex to a relative `G`-complex `(Y, D_Y)` is `G`-homotopic to a cellular map: there is a
`G`-homotopy `H` with `H(0, ·) = f` and `H(1, X_n) ⊆ Y_n` for all `n`. -/
theorem exists_cellular_homotopy (K : RelGCWComplex G (univ : Set X) ∅) {DY : Set Y}
    (KY : RelGCWComplex G (univ : Set Y) DY) (f : C(X, Y))
    (hfG : ∀ (g : G) x, f (g • x) = g • f x) :
    ∃ H : C(I × X, Y), (∀ (g : G) t x, H (t, g • x) = g • H (t, x)) ∧ (∀ x, H (0, x) = f x) ∧
      ∀ n, ∀ x ∈ K.skeleton n, H (1, x) ∈ KY.skeleton n := by
  obtain ⟨H, L, hHc, hHG, hHh, -, -, -, hLS, hLH⟩ := K.exists_extend_lift (ContinuousMap.id Y)
    (fun _ _ ↦ rfl) (S := fun n ↦ KY.skeletonLT (n + 1))
    (fun m n hmn ↦ KY.skeletonLT_mono (Nat.succ_le_succ hmn))
    (fun n g y hy ↦ KY.smul_mem_skeletonLT g hy) (fun n j ↦ by
      have hST : KY.skeletonLT (n + 1) ∩ MulAction.fixedPoints (K.isotropy n j) Y ⊆
          univ ∩ MulAction.fixedPoints (K.isotropy n j) Y :=
        inter_subset_inter_left _ (subset_univ _)
      exact ((KY.isNConnectedPair_fixedPoints (K.isotropy n j) n).hasDiskLifting hST le_rfl
        ).homeomorph_comp (Homeomorph.refl _) (Homeomorph.setCongr (univ_inter _)))
    (fun p ↦ f p.2) (f.continuous.comp continuous_snd).continuousOn
    (fun g t x _ ↦ hfG g x) f f.continuous.continuousOn (fun g a ha ↦ hfG g a)
    (fun a ha ↦ ha.elim) (fun a ha ↦ ha.elim)
  have hHcont : Continuous H := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact hHc
  refine ⟨⟨H, hHcont⟩, fun g t x ↦ hHG g t x (mem_univ x), fun x ↦ hHh (0, x)
    (.inl ⟨rfl, mem_univ x⟩), fun n x hx ↦ ?_⟩
  change H (1, x) ∈ KY.skeletonLT (n + 1)
  rw [← hLH x (mem_univ x)]
  exact hLS n x hx

end RelGCWComplex

end TopComb
