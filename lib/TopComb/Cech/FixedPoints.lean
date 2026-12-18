module

public import TopComb.Cech.Basic
public import Mathlib.Topology.Algebra.ConstMulAction

@[expose] public section

/-!
# `G`-coverings adapted to fixed points

Bredon, *Introduction to Compact Transformation Groups*, Proposition III.6.5 and the remark after
it (p. 139). For a `G`-covering `𝒱` of `X` and `A ⊆ X`, `A^G` is `A ∩ X^G` and the fixed
subcomplex `L^G` of a subcomplex `L` of `K(𝒱)` is `Smith.fixedSubcomplex G L`, the faces of `L`
whose vertices are fixed, as a subcomplex on the vertices of `K(𝒱)`;
`Cech.mem_preFixedComplex_iff` relates it to `Smith.preFixedComplex G L` on the fixed vertices.

* `Cech.GCovering.smul_eq_of_mem_fixedPoints`: a member containing a fixed point is invariant.
* `Cech.GCovering.nerveRel_inter_fixedPoints_le`: `K(𝒱|A^G) ⊆ K(𝒱|A)^G` for every
  `G`-covering.
* `Cech.GCovering.FixedMeets 𝒱 A`: every invariant member meeting `A` meets `A^G`. Then
  `K(𝒱|A)^G ⊆ K̄(𝒱|A^G)` (`FixedMeets.fixedSubcomplex_nerveRel_le`, and conversely
  `fixedMeets_of_fixedSubcomplex_le`), `K̄(𝒱|A)^G = K̄(𝒱|A^G)`
  (`FixedMeets.fixedSubcomplex_nerveFull_eq`, the remark after III.6.5) and, for `A = X`,
  `K(𝒱)^G = K̄(𝒱|X^G)` (`FixedMeets.fixedSubcomplex_nerve_eq`).
* `Cech.GCovering.exists_refines_fixedMeets`: for a finite group acting on a Hausdorff space,
  every covering has a `G`-covering refinement with `FixedMeets 𝒱 A` and `FixedMeets 𝒱 X`, for
  a closed set `A`. `Cech.GCovering.exists_refines_fixedPoints` collects the inclusions of
  Proposition III.6.5.
-/

noncomputable section

open Set Finset AbstractSimplicialComplex MulAction
open scoped Pointwise

namespace TopComb.Cech

universe u

/-- Faces of `L^G` on the fixed vertices are the faces of `L` with fixed vertices. -/
theorem mem_preFixedComplex_iff {V : Type*} {G : Type*} [Group G] [MulAction G V]
    (L : PreAbstractSimplicialComplex V) (s : Finset (fixedPoints G V)) :
    s ∈ Smith.preFixedComplex G L ↔
      s.map (Function.Embedding.subtype _) ∈ Smith.fixedSubcomplex G L := by
  have e : s ∈ Smith.preFixedComplex G L ↔ s.map (Function.Embedding.subtype _) ∈ L :=
    PreAbstractSimplicialComplex.mem_restrict_iff_map L _ s
  refine ⟨fun h => ⟨e.mp h, ?_⟩, fun h => e.mpr h.1⟩
  intro v hv g
  obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hv
  exact w.2 g

namespace GCovering

variable {G : Type*} {X : Type u} [Group G] [MulAction G X] [TopologicalSpace X]
  {𝒱 : GCovering G X}

/-- A member of a `G`-covering containing a fixed point is invariant (Bredon, p. 139). -/
theorem smul_eq_of_mem_fixedPoints {V : Set X} (hV : V ∈ 𝒱.sets) {y : X} (hy : y ∈ V)
    (hyf : y ∈ fixedPoints G X) (g : G) : g • V = V :=
  𝒱.eq_of_inter g V hV ⟨y, hy, hyf g ▸ smul_mem_smul_set hy⟩

/-- A vertex containing a fixed point is fixed. -/
theorem Vertex.smul_eq_of_mem_fixedPoints {V : 𝒱.Vertex} {y : X} (hy : y ∈ V.val)
    (hyf : y ∈ fixedPoints G X) (g : G) : g • V = V :=
  Vertex.ext (GCovering.smul_eq_of_mem_fixedPoints V.mem hy hyf g)

/-- **`K(𝒱|A^G) ⊆ K(𝒱|A)^G`** (Bredon, p. 139), for every `G`-covering. -/
theorem nerveRel_inter_fixedPoints_le (A : Set X) :
    𝒱.nerveRel (A ∩ fixedPoints G X) ≤ Smith.fixedSubcomplex G (𝒱.nerveRel A) := by
  rintro s ⟨hs, y, hy, hyA, hyf⟩
  exact ⟨⟨hs, y, hy, hyA⟩, fun V hV =>
    Vertex.smul_eq_of_mem_fixedPoints (mem_iInter₂.mp hy V hV) hyf⟩

variable (𝒱) in
/-- Every invariant member of `𝒱` meeting `A` meets `A^G = A ∩ X^G` (Bredon, p. 139). -/
def FixedMeets (A : Set X) : Prop :=
  ∀ V ∈ 𝒱.sets, (∀ g : G, g • V = V) → (V ∩ A).Nonempty →
    (V ∩ (A ∩ fixedPoints G X)).Nonempty

/-- `K̄(𝒱|A^G) ⊆ K̄(𝒱|A)^G` for every `G`-covering. -/
theorem nerveFull_inter_fixedPoints_le (A : Set X) :
    𝒱.nerveFull (A ∩ fixedPoints G X) ≤ Smith.fixedSubcomplex G (𝒱.nerveFull A) := by
  intro s hs
  refine ⟨⟨hs.1, fun V hV => ?_⟩, fun V hV g => ?_⟩
  · exact ((mem_nerveFull.mp hs).2 V hV).mono (inter_subset_inter_right _ inter_subset_left)
  · obtain ⟨y, hyV, -, hyf⟩ := (mem_nerveFull.mp hs).2 V hV
    exact Vertex.smul_eq_of_mem_fixedPoints hyV hyf g

/-- **`K(𝒱|A)^G ⊆ K̄(𝒱|A^G)`** (Bredon, p. 139) when invariant members meeting `A` meet `A^G`. -/
theorem FixedMeets.fixedSubcomplex_nerveRel_le {A : Set X} (h : 𝒱.FixedMeets A) :
    Smith.fixedSubcomplex G (𝒱.nerveRel A) ≤ 𝒱.nerveFull (A ∩ fixedPoints G X) := by
  rintro s ⟨⟨hs, y, hy, hyA⟩, hfix⟩
  refine ⟨⟨hs, y, hy⟩, fun V hV => ?_⟩
  exact h V.val V.mem (fun g => congrArg Vertex.val (hfix V hV g))
    ⟨y, mem_iInter₂.mp hy V hV, hyA⟩

/-- Conversely, `K(𝒱|A)^G ⊆ K̄(𝒱|A^G)` gives `FixedMeets 𝒱 A`: apply it to a vertex. -/
theorem fixedMeets_of_fixedSubcomplex_le {A : Set X}
    (h : Smith.fixedSubcomplex G (𝒱.nerveRel A) ≤ 𝒱.nerveFull (A ∩ fixedPoints G X)) :
    𝒱.FixedMeets A := by
  intro V hV hinv ⟨y, hyV, hyA⟩
  let W : 𝒱.Vertex := ⟨V, hV, y, hyV⟩
  have hW : {W} ∈ Smith.fixedSubcomplex G (𝒱.nerveRel A) := by
    refine ⟨⟨Finset.singleton_nonempty W, y, by simpa using hyV, hyA⟩, fun U hU g => ?_⟩
    rw [Finset.mem_singleton.mp hU]
    exact Vertex.ext (hinv g)
  exact (mem_nerveFull.mp (h hW)).2 W (Finset.mem_singleton_self W)

/-- **`K̄(𝒱|A)^G = K̄(𝒱|A^G)`** (Bredon, remark after Proposition III.6.5, p. 139). -/
theorem FixedMeets.fixedSubcomplex_nerveFull_eq {A : Set X} (h : 𝒱.FixedMeets A) :
    Smith.fixedSubcomplex G (𝒱.nerveFull A) = 𝒱.nerveFull (A ∩ fixedPoints G X) := by
  refine le_antisymm (fun s ⟨hs, hfix⟩ => ⟨hs.1, fun V hV => ?_⟩)
    (nerveFull_inter_fixedPoints_le A)
  exact h V.val V.mem (fun g => congrArg Vertex.val (hfix V hV g))
    ((mem_nerveFull.mp hs).2 V hV)

/-- **`K(𝒱)^G = K̄(𝒱|X^G)`** (Bredon, p. 139) when every invariant member meets `X^G`. -/
theorem FixedMeets.fixedSubcomplex_nerve_eq (h : 𝒱.FixedMeets univ) :
    Smith.fixedSubcomplex G 𝒱.nerve.toPreAbstractSimplicialComplex =
      𝒱.nerveFull (fixedPoints G X) := by
  have hfull : 𝒱.nerveFull univ = 𝒱.nerve.toPreAbstractSimplicialComplex :=
    le_antisymm (fun _ hs => hs.1) fun _ hs =>
      mem_nerveFull.mpr ⟨hs, fun V _ => by rw [Set.inter_univ]; exact V.nonempty⟩
  rw [← hfull, h.fixedSubcomplex_nerveFull_eq, Set.univ_inter]

section Construction

variable [Finite G] [T2Space X] [ContinuousConstSMul G X]

/-- **`G`-coverings adapted to fixed points** (Bredon, proof of Proposition III.6.5, p. 139).
Let `G` be finite and `X` Hausdorff, and let `A` be closed. Every covering `𝒰` of `X` has a
`G`-covering refinement `𝒱` such that every invariant member meeting `A` meets `A^G` and every
invariant member meets `X^G`. The members are the translates of neighbourhoods `V_x` of the
points `x`: `V_x` is invariant under `G_x`, disjoint from `g V_x` for `g ∉ G_x`, small (each
`g V_x` lies in a member of `𝒰`), and disjoint from `A` if `x ∉ A`. -/
theorem exists_refines_fixedMeets {H : Type*} [Group H] [MulAction H X] (𝒰 : GCovering H X)
    {A : Set X} (hA : IsClosed A) :
    ∃ 𝒱 : GCovering G X, 𝒱.Refines 𝒰 ∧ 𝒱.FixedMeets A ∧ 𝒱.FixedMeets univ := by
  classical
  -- disjoint open neighbourhoods of the points of each orbit
  have hsep : ∀ x : X, ∃ O : X → Set X, (∀ y, y ∈ O y ∧ IsOpen (O y)) ∧
      (range fun g : G => g • x).PairwiseDisjoint O := fun x =>
    (finite_range _).t2_separation
  choose O hO hOdisj using hsep
  choose u hu hxu using 𝒰.exists_mem
  let N : X → Set X := fun x =>
    (⋂ g : G, g⁻¹ • (O x (g • x) ∩ u (g • x))) ∩ (if x ∈ A then univ else Aᶜ)
  let V : X → Set X := fun x => ⋂ h : stabilizer G x, (h : G) • N x
  have hNopen : ∀ x, IsOpen (N x) := fun x => by
    refine (isOpen_iInter_of_finite fun g => ((hO x _).2.inter
      (𝒰.isOpen _ (hu _))).smul _).inter ?_
    split_ifs
    exacts [isOpen_univ, hA.isOpen_compl]
  have hVopen : ∀ x, IsOpen (V x) := fun x =>
    isOpen_iInter_of_finite fun h => (hNopen x).smul _
  have hxN : ∀ x, x ∈ N x := fun x => by
    refine ⟨mem_iInter.mpr fun g => ?_, ?_⟩
    · rw [mem_smul_set_iff_inv_smul_mem, inv_inv]
      exact ⟨(hO x _).1, hxu _⟩
    · split_ifs with hx
      exacts [mem_univ x, hx]
  have hxV : ∀ x, x ∈ V x := fun x => mem_iInter.mpr fun h => by
    have : (h : G) • x ∈ (h : G) • N x := smul_mem_smul_set (hxN x)
    rwa [h.2] at this
  have hVN : ∀ x, V x ⊆ N x := fun x => by
    have h1 := iInter_subset (fun h : stabilizer G x => (h : G) • N x) 1
    simpa only [OneMemClass.coe_one, one_smul] using h1
  have hVfix : ∀ x (k : G), k • x = x → k • V x = V x := fun x k hk => by
    change k • ⋂ h : stabilizer G x, (h : G) • N x = ⋂ h : stabilizer G x, (h : G) • N x
    rw [smul_set_iInter]
    simp_rw [smul_smul]
    exact (Equiv.mulLeft (⟨k, hk⟩ : stabilizer G x)).iInf_comp
      (g := fun h : stabilizer G x => (h : G) • N x)
  have hVsub : ∀ x (k : G), k • V x ⊆ O x (k • x) ∩ u (k • x) := fun x k => by
    refine (smul_set_mono ((hVN x).trans (inter_subset_left.trans (iInter_subset _ k)))).trans ?_
    rw [smul_inv_smul]
  have hVO : ∀ x, V x ⊆ O x x := fun x => by
    have h1 := hVsub x 1
    rw [one_smul, one_smul] at h1
    exact h1.trans inter_subset_left
  have hVdisj : ∀ x (k : G), k • x ≠ x → Disjoint (k • V x) (V x) := fun x k hk => by
    have hd : Disjoint (O x (k • x)) (O x x) :=
      hOdisj x (mem_range_self k) ⟨1, one_smul G x⟩ hk
    exact hd.mono ((hVsub x k).trans inter_subset_left) (hVO x)
  have hVprim : ∀ x (k : G), (V x ∩ k • V x).Nonempty → k • V x = V x := fun x k hne => by
    by_contra hk'
    have hk : k • x ≠ x := fun h => hk' (hVfix x k h)
    obtain ⟨y, hy, hky⟩ := hne
    exact (hVdisj x k hk).le_bot ⟨hky, hy⟩
  have hVA : ∀ x, x ∉ A → Disjoint (V x) A := fun x hx => by
    have h1 : V x ⊆ Aᶜ := by
      have h2 := (hVN x).trans inter_subset_right
      simpa only [hx, ↓reduceIte] using h2
    exact subset_compl_iff_disjoint_right.mp h1
  have hVinv : ∀ x, (∀ k : G, k • V x = V x) → x ∈ fixedPoints G X := fun x hinv k => by
    by_contra hk
    have hd := hVdisj x k hk
    rw [hinv k, disjoint_self] at hd
    exact (hd ▸ hxV x : x ∈ (⊥ : Set X))
  -- the `G`-covering by the translates of the `V x`
  let 𝒱 : GCovering G X :=
    { sets := range fun p : G × X => p.1 • V p.2
      isOpen := by
        rintro _ ⟨⟨g, x⟩, rfl⟩
        exact (hVopen x).smul g
      sUnion_eq := eq_univ_of_forall fun x =>
        mem_sUnion.mpr ⟨(1 : G) • V x, ⟨(1, x), rfl⟩, by rw [one_smul]; exact hxV x⟩
      smul_mem := by
        rintro k _ ⟨⟨g, x⟩, rfl⟩
        exact ⟨(k * g, x), mul_smul k g (V x)⟩
      eq_of_inter := by
        rintro k _ ⟨⟨g, x⟩, rfl⟩ ⟨y, hy, hky⟩
        dsimp only at hy hky ⊢
        have hne : (V x ∩ (g⁻¹ * k * g) • V x).Nonempty := by
          refine ⟨g⁻¹ • y, ?_, ?_⟩
          · rwa [← mem_smul_set_iff_inv_smul_mem]
          · rw [mul_smul, mul_smul]
            exact smul_mem_smul_set hky
        have h := hVprim x _ hne
        calc k • g • V x = g • (g⁻¹ * k * g) • V x := by
              rw [smul_smul, smul_smul, mul_assoc, mul_inv_cancel_left]
          _ = g • V x := by rw [h] }
  have key : ∀ B : Set X, (∀ x, x ∉ B → Disjoint (V x) B) → 𝒱.FixedMeets B := by
    rintro B hB _ ⟨⟨g, x⟩, rfl⟩ hinv hmeet
    dsimp only at hinv hmeet ⊢
    -- `V x` is invariant, so `x` is fixed
    have hVx : ∀ k : G, k • V x = V x := fun k => by
      have h := hinv (g * k * g⁻¹)
      rw [smul_smul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, ← smul_smul] at h
      simpa using congrArg (g⁻¹ • ·) h
    have hxf := hVinv x hVx
    rw [hVx g] at hmeet ⊢
    by_cases hxB : x ∈ B
    · exact ⟨x, hxV x, hxB, hxf⟩
    · exact absurd hmeet (disjoint_iff_inter_eq_empty.mp (hB x hxB) ▸ not_nonempty_empty)
  refine ⟨𝒱, ?_, key A hVA, key univ fun x hx => absurd (mem_univ x) hx⟩
  rintro _ ⟨⟨g, x⟩, rfl⟩
  exact ⟨u (g • x), hu _, (hVsub x g).trans inter_subset_right⟩

/-- **Proposition III.6.5** (Bredon, p. 139), with the remark after it. Let `G` be finite, `X`
Hausdorff and `A` closed. Every covering `𝒰` of `X` has a `G`-covering refinement `𝒱` with
`K(𝒱|A^G) ⊆ K(𝒱|A)^G ⊆ K̄(𝒱|A^G)`, `K(𝒱|X^G) ⊆ K(𝒱)^G = K̄(𝒱|X^G)` and
`K̄(𝒱|A)^G = K̄(𝒱|A^G)`. -/
theorem exists_refines_fixedPoints {H : Type*} [Group H] [MulAction H X] (𝒰 : GCovering H X)
    {A : Set X} (hA : IsClosed A) :
    ∃ 𝒱 : GCovering G X, 𝒱.Refines 𝒰 ∧
      𝒱.nerveRel (A ∩ fixedPoints G X) ≤ Smith.fixedSubcomplex G (𝒱.nerveRel A) ∧
      Smith.fixedSubcomplex G (𝒱.nerveRel A) ≤ 𝒱.nerveFull (A ∩ fixedPoints G X) ∧
      𝒱.nerveRel (fixedPoints G X) ≤
        Smith.fixedSubcomplex G 𝒱.nerve.toPreAbstractSimplicialComplex ∧
      Smith.fixedSubcomplex G 𝒱.nerve.toPreAbstractSimplicialComplex =
        𝒱.nerveFull (fixedPoints G X) ∧
      Smith.fixedSubcomplex G (𝒱.nerveFull A) = 𝒱.nerveFull (A ∩ fixedPoints G X) := by
  obtain ⟨𝒱, h𝒱, hA', hX⟩ := exists_refines_fixedMeets (G := G) 𝒰 hA
  refine ⟨𝒱, h𝒱, nerveRel_inter_fixedPoints_le A, hA'.fixedSubcomplex_nerveRel_le, ?_,
    hX.fixedSubcomplex_nerve_eq, hA'.fixedSubcomplex_nerveFull_eq⟩
  have h := nerveRel_inter_fixedPoints_le (𝒱 := 𝒱) univ
  rw [Set.univ_inter] at h
  refine h.trans fun s hs => ⟨𝒱.nerveRel_le univ hs.1, hs.2⟩

end Construction

end GCovering

end TopComb.Cech
