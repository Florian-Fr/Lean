module

public import TopComb.BorelCech.GysinOver
public import TopComb.BorelCech.Stages
public import TopComb.TransformationGroups.Lashof

/-!
# The Gysin sequence of equivariant Čech cohomology

Let `G` be a compact path connected group with a Thom class of even degree `d`
(`Cech.EvenThom.IsThomGroup`; for the circle `d = 2`, for the unit quaternions `d = 4`). For every
paracompact Hausdorff `G`-space `X`, every closed invariant subset `A` and every module `M` the
**Gysin sequence** of `X → EG ×_G X → BG` is exact:

`⋯ → Ȟⁱ_G(X, A; M) --t ·--> Ȟᵈ⁺ⁱ_G(X, A; M) --i^*--> Ȟᵈ⁺ⁱ(X, A; M) --∂--> Ȟⁱ⁺¹_G(X, A; M) → ⋯`,

with the **Euler class** `t ∈ Hᵈ(BG; R)` (`BorelCech.eulerClass`), acting by the module structure of
`BorelCech/Products.lean`, and the restriction `i^*` to the fibre; `i^*` is bijective in the degrees
`< d − 1` and injective in degree `d − 1`. This is the sequence of the free `G`-spaces `E_N × X` for
the joins `E_N` of `N + 1` copies of `G`, for large `N` (Bredon, *Introduction to Compact
Transformation Groups*, pp. 161 and 370). No finiteness condition is imposed on `X`.

* `BorelCech.toStage_eulerClass`: `t` restricts to the Euler classes of all `E_N`.
* `BorelCech.boundary`, `BorelCech.toStage_boundary`: the boundary map `∂` and its restrictions.
* `BorelCech.exact_act_fibreMap`, `BorelCech.exact_fibreMap_boundary`,
  `BorelCech.exact_boundary_act`: exactness.
* `BorelCech.injective_fibreMap`, `BorelCech.bijective_fibreMap`: the low degrees.
* `BorelCech.boundary_naturality`: naturality for equivariant maps of pairs.
* `BorelCech.boundary_cup`: `∂(x ∪ i^*b) = ∂x ∪ b`, and `BorelCech.boundary_fibreMap_cup`:
  `∂(i^*b ∪ x) = (−1)^{|b|} b ∪ ∂x`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.Cech.EvenThom TopComb.JoinStages

universe v

namespace TopComb.BorelCech

section Stage

variable {G : Type} [Group G] [TopologicalSpace G]

instance t2Space_stage [T2Space G] (N : ℕ) : T2Space (stage G N) :=
  have := Lashof.t2_join G
  inferInstanceAs (T2Space (stage G N : Set (MilnorJoin G)))

instance compactSpace_stage [CompactSpace G] (N : ℕ) : CompactSpace (stage G N) :=
  isCompact_iff_compactSpace.1 (isCompact_stage N)

variable [IsTopologicalGroup G] {X : Type} [TopologicalSpace X] [MulAction G X] {R : Type v}
  [CommRing R] {M : ModuleCat.{v} R}

/-- **The projections `E_N × X → X` induce bijections** `Ȟⁿ(X, A; M) → Ȟⁿ(E_N × X, E_N × A; M)` for
`n < N`. -/
theorem bijective_totalPull_stage {A : SubMulAction G X} (hA : IsClosed (A : Set X)) {n N : ℕ}
    (h : n < N) : Function.Bijective (totalPull (stage G N) A M n).hom := by
  have h₁ := Cech.bijective_cohomologyMap_stage_snd_pair G (N := N) (M := M) hA h
  have hS : orbitMk G (stage G N × X) ⁻¹' orbitSet G (stage G N) (A : Set X) =
      Prod.snd ⁻¹' (A : Set X) :=
    Set.ext fun p => mk_mem_orbitSet (smul_coe_subset A)
  have h₂ := bijective_cohomologyMap_id_of_eq.{0, v} (M := M) (n := n) hS hS.subset
  refine (congrArg Function.Bijective (funext fun y => ?_)).mpr (h₂.comp h₁)
  exact (cohomologyMap_cohomologyMap_apply.{0, v} M n continuous_id continuous_snd continuous_snd
    (fun _ => rfl) hS.subset subset_rfl (preimage_orbitSet_subset A) y).symm

end Stage

section Sequence

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [PathConnectedSpace G] {R : Type v} [CommRing R] {d : ℕ}
  {V : Cech.cohomology PUnit.{1} (PUnit.{1} × OrbitCyl G G)
    (Prod.snd ⁻¹' orbitCylBottom G G) (Smith.fieldCoeff.{v, 0} R) d} (hT : IsThomGroup G V)

/-- **The Euler class** `t ∈ Hᵈ(BG; R)`: the class that restricts to the Euler classes of the free
`G`-spaces `E_N` (`BorelCech.toStage_eulerClass`). -/
def eulerClass : classifyingCohomology G R d :=
  ((bijective_toStage_empty (G := G) (X := PUnit.{1}) (N := d + 1) d.lt_succ_self).2
    (overEuler hT (hasSliceCover_stage G (d + 1)))).choose

/-- **The Euler class restricts to the Euler classes of the stages.** -/
theorem toStage_eulerClass (N : ℕ) : (toStage N ∅ _ d).hom (eulerClass hT) =
    overEuler hT (hasSliceCover_stage G N) := by
  have h₀ : (toStage (d + 1) ∅ _ d).hom (eulerClass hT) =
      overEuler hT (hasSliceCover_stage G (d + 1)) :=
    ((bijective_toStage_empty (G := G) (X := PUnit.{1}) (N := d + 1) d.lt_succ_self).2
      (overEuler hT (hasSliceCover_stage G (d + 1)))).choose_spec
  rcases le_total N (d + 1) with h | h
  · rw [← stageRestrict_toStage h, h₀]
    exact mapOver_overEuler hT _ _ (stageMapLE G h) fun _ _ => rfl
  · apply (bijective_stageRestrict (G := G) (X := PUnit.{1}) ⊥ isClosed_empty d.lt_succ_self h).1
    refine (stageRestrict_toStage h _).trans (h₀.trans ?_)
    exact (mapOver_overEuler hT _ _ (stageMapLE G h) fun _ _ => rfl).symm

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [ParacompactSpace X] {A : SubMulAction G X} (hA : IsClosed (A : Set X)) {M : ModuleCat.{v} R}

/-- **The boundary map of the Gysin sequence** `∂ : Ȟⁿ(X, A; M) → Ȟⁱ_G(X, A; M)`, `d + i = n + 1`:
the class that restricts to the classes `∂x` of `Ȟⁱ(E_N ×_G X, E_N ×_G A; M)`
(`BorelCech.toStage_boundary`). -/
def boundary {i n : ℕ} (h : d + i = n + 1) :
    Cech.cohomology PUnit.{1} X (A : Set X) M n →ₗ[R] cohomology G X (A : Set X) M i :=
  (LinearEquiv.ofBijective (toStage (G := G) (n + 2) (A : Set X) M i).hom
    (bijective_toStage A hA (by omega))).symm.toLinearMap ∘ₗ
      overBoundary hT (hasSliceCover_stage G (n + 2)) hA h

/-- **The boundary map restricts to the boundary maps of the stages.** -/
theorem toStage_boundary {i n : ℕ} (h : d + i = n + 1) (N : ℕ)
    (x : Cech.cohomology PUnit.{1} X (A : Set X) M n) :
    (toStage N (A : Set X) M i).hom (boundary hT hA h x) =
      overBoundary hT (hasSliceCover_stage G N) hA h x := by
  have h₀ : (toStage (n + 2) (A : Set X) M i).hom (boundary hT hA h x) =
      overBoundary hT (hasSliceCover_stage G (n + 2)) hA h x :=
    LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _
      (bijective_toStage (G := G) (M := M) (n := i) A hA (N := n + 2) (by omega))) _
  have key : ∀ {N N' : ℕ} (hN : N ≤ N'), (stageRestrict hN (A : Set X) M i).hom
      (overBoundary hT (hasSliceCover_stage G N') hA h x) =
        overBoundary hT (hasSliceCover_stage G N) hA h x := by
    intro N N' hN
    refine (overBoundary_naturality hT _ (hasSliceCover_stage G N) hA hA (stageMapLE G hN)
      (.id X) (fun _ _ => rfl) (fun _ _ => rfl) subset_rfl h x).trans ?_
    refine congrArg _ ?_
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyMap_id _ _ _)) x
  rcases le_total N (n + 2) with hN | hN
  · rw [← stageRestrict_toStage hN, h₀, key]
  · apply (bijective_stageRestrict (G := G) A hA (N := n + 2) (n := i) (by omega) hN).1
    rw [stageRestrict_toStage, h₀, key]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [PathConnectedSpace G]
  [ContinuousSMul G X] [T2Space X] [ParacompactSpace X] in
include hA in
/-- The restriction to the fibre factors through the stages. -/
theorem fibreMapOver_toStage {N n : ℕ} (e : stage G N) (x : cohomology G X (A : Set X) M n) :
    (fibreMapOver (G := G) e (A : Set X) M n).hom ((toStage N (A : Set X) M n).hom x) =
      (fibreMap (A : Set X) M n).hom x := by
  refine (fibreMapOver_naturality (φ := MonoidHom.id G) (i := stageMap G N) (f := .id X)
    (fun _ _ => rfl) (fun _ _ => rfl) (subset_refl _) e x).trans ?_
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyMap_id _ _ _)) _).trans ?_
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (fibreMapOver_eq_fibreMap (stageMap G N e) hA n)) x

variable (G) in
/-- The first vertex as a point of the stage `E_N`. -/
def stagePoint (N : ℕ) : stage G N :=
  ⟨vertexPoint 0 1, vertexPoint_mem_stage (Nat.zero_le _) 1⟩

include hA in
/-- **The Gysin sequence, exactness at `Ȟⁿ_G(X, A; M)`**, `d + i = n`:
`Ȟⁱ_G(X, A) --t ·--> Ȟⁿ_G(X, A) --i^*--> Ȟⁿ(X, A)`. -/
theorem exact_act_fibreMap {i n : ℕ} (h : d + i = n) :
    Function.Exact (act (X := X) (A := A) (M := M) h (eulerClass hT))
      (fibreMap (G := G) (A : Set X) M n).hom :=
  exact_of_ladder (γ := id) (exact_act_fibreMapOver hT (hasSliceCover_stage G (n + 1)) hA h
      (bijective_totalPull_stage hA n.lt_succ_self) (stagePoint G (n + 1)))
    (bijective_toStage A hA (by omega)).2 (bijective_toStage A hA n.lt_succ_self).1
    Function.injective_id rfl
    (fun a => (toStage_act (n + 1) h (eulerClass hT) a).trans
      (congrArg (fun b => act h b _) (toStage_eulerClass hT (n + 1))))
    fun x => (fibreMapOver_toStage hA _ x).symm

/-- **The Gysin sequence, exactness at `Ȟⁿ(X, A; M)`**, `d + i = n + 1`:
`Ȟⁿ_G(X, A) --i^*--> Ȟⁿ(X, A) --∂--> Ȟⁱ_G(X, A)`. -/
theorem exact_fibreMap_boundary {i n : ℕ} (h : d + i = n + 1) :
    Function.Exact (fibreMap (G := G) (A : Set X) M n).hom (boundary (M := M) hT hA h) :=
  exact_of_ladder (β := id) (exact_fibreMapOver_overBoundary hT (hasSliceCover_stage G (n + 2)) hA
      h (bijective_totalPull_stage hA (by omega)) (stagePoint G (n + 2)))
    (bijective_toStage A hA (by omega)).2 Function.injective_id
    (bijective_toStage A hA (by omega)).1 (map_zero _)
    (fun x => (fibreMapOver_toStage hA _ x).symm) fun x => toStage_boundary hT hA h (n + 2) x

/-- **The Gysin sequence, exactness at `Ȟⁱ_G(X, A; M)`**, `d + i = n + 1`:
`Ȟⁿ(X, A) --∂--> Ȟⁱ_G(X, A) --t ·--> Ȟⁿ⁺¹_G(X, A)`. -/
theorem exact_boundary_act {i n : ℕ} (h : d + i = n + 1) :
    Function.Exact (boundary (M := M) hT hA h)
      (act (X := X) (A := A) (M := M) h (eulerClass hT)) :=
  exact_of_ladder (α := id) (exact_overBoundary_act hT (hasSliceCover_stage G (n + 2)) hA h
      (bijective_totalPull_stage hA (by omega)))
    Function.surjective_id (bijective_toStage A hA (by omega)).1
    (bijective_toStage A hA (by omega)).1 (map_zero _)
    (fun x => toStage_boundary hT hA h (n + 2) x)
    fun a => (toStage_act (n + 2) h (eulerClass hT) a).trans
      (congrArg (fun b => act h b _) (toStage_eulerClass hT (n + 2)))

include hT hA in
/-- **The Gysin sequence in the degrees `≤ d − 1`**: `i^* : Ȟⁿ_G(X, A; M) → Ȟⁿ(X, A; M)` is
injective for `n < d`. -/
theorem injective_fibreMap {n : ℕ} (hn : n < d) :
    Function.Injective (fibreMap (G := G) (A : Set X) M n).hom :=
  (congrArg Function.Injective (funext fun x => fibreMapOver_toStage hA (stagePoint G (n + 1))
    x)).mp ((injective_fibreMapOver hT (hasSliceCover_stage G (n + 1)) hA hn
      (bijective_totalPull_stage hA n.lt_succ_self) _).comp
        (bijective_toStage A hA n.lt_succ_self).1)

include hT hA in
/-- **The Gysin sequence in the degrees `< d − 1`**: `i^* : Ȟⁿ_G(X, A; M) → Ȟⁿ(X, A; M)` is
bijective for `n + 1 < d`. -/
theorem bijective_fibreMap {n : ℕ} (hn : n + 1 < d) :
    Function.Bijective (fibreMap (G := G) (A : Set X) M n).hom :=
  (congrArg Function.Bijective (funext fun x => fibreMapOver_toStage hA (stagePoint G (n + 1))
    x)).mp ((bijective_fibreMapOver hT (hasSliceCover_stage G (n + 1)) hA hn
      (bijective_totalPull_stage hA n.lt_succ_self) _).comp
        (bijective_toStage A hA n.lt_succ_self))

section Naturality

variable {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
  [ParacompactSpace Y] {B : SubMulAction G Y} (hB : IsClosed (B : Set Y))

/-- **Naturality of the boundary map** for equivariant maps `f : (X, A) → (Y, B)`:
`f^*(∂y) = ∂(f^*y)`. -/
theorem boundary_naturality (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hAB : (A : Set X) ⊆ f ⁻¹' B) {i n : ℕ} (h : d + i = n + 1)
    (y : Cech.cohomology PUnit.{1} Y (B : Set Y) M n) :
    (mapOver (MonoidHom.id G) (.id (MilnorJoin G)) f (fun _ _ => rfl) hf hAB M i).hom
        (boundary hT hB h y) =
      boundary hT hA h ((Cech.cohomologyMap (G := PUnit.{1}) .rel M n f.continuous
        (fun _ _ => rfl) hAB).hom y) := by
  apply (bijective_toStage (G := G) (M := M) (n := i) A hA (N := n + 2) (by omega)).1
  rw [toStage_boundary, toStage_naturality, toStage_boundary]
  exact overBoundary_naturality hT _ _ hB hA (.id (stage G (n + 2))) f (fun _ _ => rfl) hf hAB h y

end Naturality

section Products

variable {M₁ M₂ M₃ : ModuleCat.{v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)

/-- **The boundary map and the products** (compare Bredon, *Introduction to Compact Transformation
Groups*, p. 162): `∂(x ∪ i^*b) = ∂x ∪ b` for `x ∈ Ȟⁿ(X, A; M₁)` and `b ∈ Ȟ^q_G(X; M₂)`. -/
theorem boundary_cup {n q r i j : ℕ} (h : n + q = r) (hi : d + i = n + 1) (hj : d + j = r + 1)
    (hij : i + q = j) (x : Cech.cohomology PUnit.{1} X (A : Set X) M₁ n)
    (b : cohomology G X ∅ M₂ q) :
    boundary hT hA hj (Cech.cup μ (subset_union_left (t := ∅)) h x
        ((fibreMap ∅ M₂ q).hom b)) =
      cup μ (subset_union_left (t := ∅)) hij (boundary hT hA hi x) b := by
  apply (bijective_toStage (G := G) (M := M₃) (n := j) A hA (N := r + 2) (by omega)).1
  rw [toStage_boundary, toStage_cup, toStage_boundary]
  have e := fibreMapOver_toStage (A := (⊥ : SubMulAction G X)) isClosed_empty
    (stagePoint G (r + 2)) b
  refine (congrArg (fun z => overBoundary hT (hasSliceCover_stage G (r + 2)) hA hj
    (Cech.cup μ (subset_union_left (t := ∅)) h x z)) e.symm).trans ?_
  exact overBoundary_cup hT (hasSliceCover_stage G (r + 2)) hA μ h hi hj hij
    (bijective_totalPull_stage (A := (⊥ : SubMulAction G X)) isClosed_empty (by omega))
    (stagePoint G (r + 2)) x _

/-- **The boundary map is linear over the equivariant cohomology of `X`** up to sign:
`∂(i^*b ∪ x) = (−1)^q b ∪ ∂x` for `b ∈ Ȟ^q_G(X; M₁)` and `x ∈ Ȟⁿ(X, A; M₂)`. -/
theorem boundary_fibreMap_cup {n q r i j : ℕ} (h : q + n = r) (hi : d + i = n + 1)
    (hj : d + j = r + 1) (hij : q + i = j) (b : cohomology G X ∅ M₁ q)
    (x : Cech.cohomology PUnit.{1} X (A : Set X) M₂ n) :
    boundary hT hA hj (Cech.cup μ (subset_union_right (s := ∅)) h ((fibreMap ∅ M₁ q).hom b) x) =
      (-1 : R) ^ q • cup μ (subset_union_right (s := ∅)) hij b (boundary hT hA hi x) := by
  have h₁ := cechCup_comm μ μ.flip (fun _ _ => rfl) (subset_union_right (s := (∅ : Set X))
    (t := (A : Set X))) subset_union_left h (by omega : n + q = r) ((fibreMap ∅ M₁ q).hom b) x
  have h₂ := cup_comm μ μ.flip (fun _ _ => rfl) (subset_union_right (s := (∅ : Set X))
    (t := (A : Set X))) subset_union_left hij (by omega : i + q = j) b (boundary hT hA hi x)
  refine (congrArg _ h₁).trans (Eq.trans ?_ (congrArg ((-1 : R) ^ q • ·) h₂).symm)
  rw [map_smul, smul_smul, ← pow_add]
  refine congrArg₂ _ ?_ (boundary_cup hT hA μ.flip _ hi hj _ x b)
  exact FreeGysin.neg_one_pow_eq hT.even hi

end Products

end Sequence

end TopComb.BorelCech
