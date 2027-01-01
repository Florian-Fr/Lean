module

public import TopComb.CubeColorings.InvolutiveComplexes
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option

/-!
# Cellular chains of the boundary of the cube

The cellular chain complex of the boundary of the cube `[0, 1]^ι` with coefficients in the field
with two elements, with the antipodal involution. A face of the cube is given by a function
`F : ι → Option Bool`: the coordinate `i` is free if `F i = none`, and it is fixed to `0` or `1` if
`F i = some false` or `F i = some true`. The boundary of a face is the sum of the faces in which one
free coordinate is fixed.

## Main definitions

* `TopComb.CubeColorings.CubeFace`, `TopComb.CubeColorings.CubeFace.dim`: the faces;
* `TopComb.CubeColorings.cubeBoundary`: the boundary map on all chains;
* `TopComb.CubeColorings.cubeBoundaryComplex`: the complex of the boundary of the cube, with the
  augmentation and the involution.

## Main results

* `TopComb.CubeColorings.cubeBoundary_cubeBoundary`: `∂ ∂ = 0`.
* `TopComb.CubeColorings.surjective_aug_cubeBoundaryComplex`,
  `TopComb.CubeColorings.ker_aug_cubeBoundaryComplex`,
  `TopComb.CubeColorings.ker_d_cubeBoundaryComplex`: the augmented complex is exact below the top
  degree. This is the assumption on the source in the proof of Theorem 2.3 of arXiv:2607.19276.

The exactness is proved with one homotopy for each coordinate `k`: it is zero on the faces with
`F k ≠ some true` and makes the coordinate `k` free in the other faces. It deforms the identity to
the projection to the faces with `F k = some false`.
-/

@[expose] public section

namespace TopComb.CubeColorings

open Finset Function

variable {ι : Type*} [DecidableEq ι]

/-- The faces of the cube `[0, 1]^ι`. The coordinate `i` of `F` is free if `F i = none`. -/
abbrev CubeFace (ι : Type*) : Type _ := ι → Option Bool

/-- The chains of the cube, in all degrees. -/
abbrev CubeChain (ι : Type*) : Type _ := CubeFace ι →₀ ZMod 2

/-- The facets of a face at the coordinate `k`: the two faces in which the coordinate `k` is fixed
if it is free in `F`, and zero otherwise. -/
noncomputable def facetsAt (k : ι) : CubeChain ι →ₗ[ZMod 2] CubeChain ι :=
  Finsupp.linearCombination (ZMod 2) fun F => if F k = none then
    Finsupp.single (update F k (some false)) 1 + Finsupp.single (update F k (some true)) 1 else 0

/-- The homotopy at the coordinate `k`: it makes the coordinate free if it is fixed to `1`. -/
noncomputable def freeAt (k : ι) : CubeChain ι →ₗ[ZMod 2] CubeChain ι :=
  Finsupp.linearCombination (ZMod 2) fun F => if F k = some true then
    Finsupp.single (update F k none) 1 else 0

/-- The projection to the faces with the coordinate `k` fixed to `0`. -/
noncomputable def projAt (k : ι) : CubeChain ι →ₗ[ZMod 2] CubeChain ι :=
  Finsupp.linearCombination (ZMod 2) fun F => if F k = none then 0 else
    Finsupp.single (update F k (some false)) 1

theorem facetsAt_single (k : ι) (F : CubeFace ι) : facetsAt k (Finsupp.single F 1) =
    if F k = none then Finsupp.single (update F k (some false)) 1 +
      Finsupp.single (update F k (some true)) 1 else 0 := by
  rw [facetsAt, Finsupp.linearCombination_single, one_smul]

theorem freeAt_single (k : ι) (F : CubeFace ι) : freeAt k (Finsupp.single F 1) =
    if F k = some true then Finsupp.single (update F k none) 1 else 0 := by
  rw [freeAt, Finsupp.linearCombination_single, one_smul]

theorem projAt_single (k : ι) (F : CubeFace ι) : projAt k (Finsupp.single F 1) =
    if F k = none then 0 else Finsupp.single (update F k (some false)) 1 := by
  rw [projAt, Finsupp.linearCombination_single, one_smul]

omit [DecidableEq ι] in
theorem chain_add_self (x : CubeChain ι) : x + x = 0 := by
  ext F
  exact CharTwo.add_self_eq_zero _

omit [DecidableEq ι] in
/-- Linear maps on the chains that agree on the faces are equal. -/
theorem chain_hom_ext {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    {f g : CubeChain ι →ₗ[ZMod 2] M} (h : ∀ F, f (Finsupp.single F 1) = g (Finsupp.single F 1)) :
    f = g :=
  Finsupp.lhom_ext' fun F => LinearMap.ext_ring (h F)

theorem facetsAt_facetsAt_self (k : ι) (x : CubeChain ι) : facetsAt k (facetsAt k x) = 0 := by
  refine DFunLike.congr_fun (chain_hom_ext (f := facetsAt k ∘ₗ facetsAt k) (g := 0) fun F => ?_) x
  rw [LinearMap.comp_apply, facetsAt_single]
  split_ifs with h
  · simp [facetsAt_single]
  · simp

theorem facetsAt_comm {j k : ι} (hjk : j ≠ k) (x : CubeChain ι) :
    facetsAt j (facetsAt k x) = facetsAt k (facetsAt j x) := by
  refine DFunLike.congr_fun (chain_hom_ext (f := facetsAt j ∘ₗ facetsAt k)
    (g := facetsAt k ∘ₗ facetsAt j) fun F => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, facetsAt_single, facetsAt_single]
  by_cases hj : F j = none <;> by_cases hk : F k = none <;>
    simp [hj, hk, facetsAt_single, hjk, hjk.symm, update_comm hjk]
  exact add_add_add_comm _ _ _ _

theorem facetsAt_freeAt {j k : ι} (hjk : j ≠ k) (x : CubeChain ι) :
    facetsAt j (freeAt k x) = freeAt k (facetsAt j x) := by
  refine DFunLike.congr_fun (chain_hom_ext (f := facetsAt j ∘ₗ freeAt k)
    (g := freeAt k ∘ₗ facetsAt j) fun F => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, facetsAt_single, freeAt_single]
  by_cases hj : F j = none <;> by_cases hk : F k = some true <;>
    simp [hj, hk, facetsAt_single, freeAt_single, hjk, hjk.symm, update_comm hjk]

/-- The homotopy formula at one coordinate. -/
theorem facetsAt_freeAt_add (k : ι) (x : CubeChain ι) :
    facetsAt k (freeAt k x) + freeAt k (facetsAt k x) = x + projAt k x := by
  refine DFunLike.congr_fun (chain_hom_ext (f := facetsAt k ∘ₗ freeAt k + freeAt k ∘ₗ facetsAt k)
    (g := LinearMap.id + projAt k) fun F => ?_) x
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply,
    facetsAt_single, freeAt_single, projAt_single, LinearMap.id_apply]
  have h0 : ∀ v, F k = v → update F k v = F := fun v h => h ▸ update_eq_self k F
  rcases h : F k with _ | _ | _
  · simp [freeAt_single, h0 _ h]
  · simp [h0 _ h, chain_add_self]
  · simp [facetsAt_single, h0 _ h, add_comm]

variable [Fintype ι]

/-- **The boundary map** of the cube: the sum over the free coordinates `k` of the two faces in
which `k` is fixed. -/
noncomputable def cubeBoundary : CubeChain ι →ₗ[ZMod 2] CubeChain ι := ∑ k, facetsAt k

theorem cubeBoundary_apply (x : CubeChain ι) : cubeBoundary x = ∑ k, facetsAt k x := by
  simp [cubeBoundary]

/-- **`∂ ∂ = 0`.** -/
theorem cubeBoundary_cubeBoundary (x : CubeChain ι) : cubeBoundary (cubeBoundary x) = 0 := by
  simp only [cubeBoundary_apply, map_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) (fun p _ => ?_) (fun p _ hp h => ?_)
    (fun _ _ => mem_univ _) fun _ _ => rfl
  · by_cases h : p.1 = p.2
    · simp [h, facetsAt_facetsAt_self]
    · simp only
      rw [facetsAt_comm h, chain_add_self]
  · refine hp ?_
    have h1 : p.2 = p.1 := congrArg Prod.fst h
    rw [h1, facetsAt_facetsAt_self]

theorem cubeBoundary_freeAt_add (k : ι) (x : CubeChain ι) :
    cubeBoundary (freeAt k x) + freeAt k (cubeBoundary x) = x + projAt k x := by
  simp only [cubeBoundary_apply, map_sum]
  rw [← Finset.sum_add_distrib, ← facetsAt_freeAt_add k x]
  exact Finset.sum_eq_single k (fun j _ hj => by rw [facetsAt_freeAt hj, chain_add_self]) (by simp)

/-! ### Dimensions -/

omit [DecidableEq ι] in
/-- The dimension of a face: the number of its free coordinates. -/
def CubeFace.dim (F : CubeFace ι) : ℕ := #{i | F i = none}

theorem CubeFace.dim_update_some {F : CubeFace ι} {k : ι} (h : F k = none) (b : Bool) :
    CubeFace.dim (update F k (some b)) + 1 = CubeFace.dim F := by
  have h1 : (univ.filter fun i => update F k (some b) i = none) =
      (univ.filter fun i => F i = none).erase k := by
    ext i
    by_cases hi : i = k
    · subst hi
      simp
    · simp [hi]
  rw [CubeFace.dim, h1, card_erase_add_one (by simpa using h), CubeFace.dim]

theorem CubeFace.dim_update_none {F : CubeFace ι} {k : ι} (h : F k ≠ none) :
    CubeFace.dim (update F k none) = CubeFace.dim F + 1 := by
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 h
  rw [← CubeFace.dim_update_some (F := update F k none) (update_self _ _ _) b, update_idem,
    ← hb, update_eq_self]

theorem CubeFace.dim_update_some_of_ne {F : CubeFace ι} {k : ι} (h : F k ≠ none) (b : Bool) :
    CubeFace.dim (update F k (some b)) = CubeFace.dim F := by
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  by_cases hi : i = k
  · subst hi
    simp [h]
  · simp [hi]

omit [DecidableEq ι] in
/-- The faces of dimension `i` in the boundary of the cube. The cube itself is excluded. -/
def cubeCells (ι : Type*) [Fintype ι] (i : ℕ) : Set (CubeFace ι) :=
  {F | CubeFace.dim F = i ∧ i < Fintype.card ι}

/-- The chains of degree `i` of the boundary of the cube. -/
abbrev cubeChains (ι : Type*) [Fintype ι] (i : ℕ) : Submodule (ZMod 2) (CubeChain ι) :=
  Finsupp.supported (ZMod 2) (ZMod 2) (cubeCells ι i)

omit [Fintype ι] [DecidableEq ι] in
/-- A linear map that sends the faces in `s` to chains with support in `t` sends chains with support
in `s` to chains with support in `t`. -/
theorem map_mem_supported {f : CubeChain ι →ₗ[ZMod 2] CubeChain ι} {s t : Set (CubeFace ι)}
    (h : ∀ F ∈ s, f (Finsupp.single F 1) ∈ Finsupp.supported (ZMod 2) (ZMod 2) t) {x : CubeChain ι}
    (hx : x ∈ Finsupp.supported (ZMod 2) (ZMod 2) s) :
    f x ∈ Finsupp.supported (ZMod 2) (ZMod 2) t := by
  rw [Finsupp.supported_eq_span_single] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨F, hF, rfl⟩
    exact h F hF
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro c a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ c ha

theorem cubeBoundary_mem {i : ℕ} {x : CubeChain ι} (hx : x ∈ cubeChains ι (i + 1)) :
    cubeBoundary x ∈ cubeChains ι i := by
  refine map_mem_supported (fun F hF => ?_) hx
  rw [cubeBoundary_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [facetsAt_single]
  split_ifs with h
  · refine add_mem (Finsupp.single_mem_supported _ _ ?_) (Finsupp.single_mem_supported _ _ ?_)
    all_goals exact ⟨Nat.succ_injective ((CubeFace.dim_update_some h _).trans hF.1),
      (Nat.lt_succ_self i).trans hF.2⟩
  · exact zero_mem _

/-- The antipode of a face. -/
def CubeFace.antipode (F : CubeFace ι) : CubeFace ι := fun i => (F i).map (!·)

omit [DecidableEq ι] [Fintype ι] in
theorem CubeFace.antipode_antipode (F : CubeFace ι) : F.antipode.antipode = F := by
  funext i
  change ((F i).map _).map _ = F i
  rcases F i with _ | b <;> simp

omit [DecidableEq ι] in
theorem CubeFace.dim_antipode (F : CubeFace ι) : F.antipode.dim = F.dim :=
  congrArg Finset.card (Finset.filter_congr fun i _ => by simp [CubeFace.antipode])

omit [Fintype ι] in
theorem CubeFace.antipode_update (F : CubeFace ι) (k : ι) (v : Option Bool) :
    CubeFace.antipode (update F k v) = update F.antipode k (v.map (!·)) := by
  funext i
  by_cases hi : i = k
  · subst hi
    simp [CubeFace.antipode]
  · simp [CubeFace.antipode, hi]

omit [DecidableEq ι] [Fintype ι] in
/-- The antipodal involution on the chains. -/
noncomputable def chainAntipode : CubeChain ι →ₗ[ZMod 2] CubeChain ι :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) CubeFace.antipode

omit [DecidableEq ι] [Fintype ι] in
theorem chainAntipode_single (F : CubeFace ι) :
    chainAntipode (Finsupp.single F 1) = Finsupp.single F.antipode 1 := by
  rw [chainAntipode, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

omit [DecidableEq ι] [Fintype ι] in
theorem chainAntipode_chainAntipode (x : CubeChain ι) : chainAntipode (chainAntipode x) = x := by
  refine DFunLike.congr_fun (chain_hom_ext (f := chainAntipode ∘ₗ chainAntipode)
    (g := LinearMap.id) fun F => ?_) x
  rw [LinearMap.comp_apply, chainAntipode_single, chainAntipode_single,
    CubeFace.antipode_antipode, LinearMap.id_apply]

theorem cubeBoundary_chainAntipode (x : CubeChain ι) :
    cubeBoundary (chainAntipode x) = chainAntipode (cubeBoundary x) := by
  simp only [cubeBoundary_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine DFunLike.congr_fun (chain_hom_ext (f := facetsAt k ∘ₗ chainAntipode)
    (g := chainAntipode ∘ₗ facetsAt k) fun F => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, chainAntipode_single, facetsAt_single,
    facetsAt_single]
  by_cases h : F k = none
  · have h' : F.antipode k = none := by simp [CubeFace.antipode, h]
    rw [ite_eq_left h, ite_eq_left h', map_add, chainAntipode_single, chainAntipode_single,
      CubeFace.antipode_update, CubeFace.antipode_update, add_comm]
    rfl
  · have h' : F.antipode k ≠ none := by simpa [CubeFace.antipode] using h
    rw [ite_eq_right h, ite_eq_right h', map_zero]

omit [DecidableEq ι] in
theorem chainAntipode_mem {i : ℕ} {x : CubeChain ι} (hx : x ∈ cubeChains ι i) :
    chainAntipode x ∈ cubeChains ι i := by
  refine map_mem_supported (fun F hF => ?_) hx
  rw [chainAntipode_single]
  exact Finsupp.single_mem_supported _ _ ⟨F.dim_antipode.trans hF.1, hF.2⟩

omit [DecidableEq ι] [Fintype ι] in
/-- The sum of the coefficients of a chain. -/
noncomputable def coeffSum : CubeChain ι →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun _ => 1

omit [DecidableEq ι] [Fintype ι] in
@[simp]
theorem coeffSum_single (F : CubeFace ι) : coeffSum (Finsupp.single F 1) = 1 := by
  rw [coeffSum, Finsupp.linearCombination_single, one_smul]

theorem coeffSum_cubeBoundary (x : CubeChain ι) : coeffSum (cubeBoundary x) = 0 := by
  refine DFunLike.congr_fun (chain_hom_ext (f := coeffSum ∘ₗ cubeBoundary) (g := 0) fun F => ?_) x
  rw [LinearMap.comp_apply, cubeBoundary_apply, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [facetsAt_single]
  split_ifs
  · rw [map_add, coeffSum_single, coeffSum_single]
    exact CharTwo.add_self_eq_zero _
  · exact map_zero _

omit [DecidableEq ι] [Fintype ι] in
theorem coeffSum_chainAntipode (x : CubeChain ι) : coeffSum (chainAntipode x) = coeffSum x := by
  refine DFunLike.congr_fun (chain_hom_ext (f := coeffSum ∘ₗ chainAntipode) (g := coeffSum)
    fun F => ?_) x
  rw [LinearMap.comp_apply, chainAntipode_single, coeffSum_single, coeffSum_single]

/-! ### The complex of the boundary of the cube -/

/-- **The cellular chain complex of the boundary of the cube** with coefficients in the field with
two elements, the augmentation that sends every vertex to `1`, and the antipodal involution. -/
noncomputable def cubeBoundaryComplex (ι : Type*) [DecidableEq ι] [Fintype ι] :
    InvolutiveComplex where
  X i := cubeChains ι i
  d _ := cubeBoundary.restrict fun _ hx => cubeBoundary_mem hx
  d_d _ x := Subtype.ext (cubeBoundary_cubeBoundary x.1)
  aug := coeffSum.domRestrict _
  aug_d x := coeffSum_cubeBoundary x.1
  inv _ := chainAntipode.restrict fun _ hx => chainAntipode_mem hx
  inv_inv _ x := Subtype.ext (chainAntipode_chainAntipode x.1)
  d_inv _ x := Subtype.ext (cubeBoundary_chainAntipode x.1)
  aug_inv x := coeffSum_chainAntipode x.1

/-- **Deformation of cycles.** Every cycle of degree `i` is, up to a boundary, a cycle of faces
whose coordinates in a set `S` are fixed to `0`. -/
theorem exists_cycle_of_fixed {i : ℕ} (hi : i + 1 < Fintype.card ι) (S : Finset ι)
    {x : CubeChain ι} (hx : x ∈ cubeChains ι i) (h : cubeBoundary x = 0) :
    ∃ y ∈ cubeChains ι (i + 1), ∃ z ∈ Finsupp.supported (ZMod 2) (ZMod 2)
      {F ∈ cubeCells ι i | ∀ k ∈ S, F k = some false}, x = cubeBoundary y + z := by
  suffices H : ∃ y ∈ cubeChains ι (i + 1), ∃ z ∈ Finsupp.supported (ZMod 2) (ZMod 2)
      {F ∈ cubeCells ι i | ∀ k ∈ S, F k = some false}, x = cubeBoundary y + z ∧
        cubeBoundary z = 0 by
    obtain ⟨y, hy, z, hz, h, -⟩ := H
    exact ⟨y, hy, z, hz, h⟩
  induction S using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, x, by simpa using hx, by simp, h⟩
  | insert k S _ ih =>
    obtain ⟨y, hy, z, hz, hxy, hz0⟩ := ih
    have h1 := cubeBoundary_freeAt_add k z
    rw [hz0, map_zero, add_zero] at h1
    refine ⟨y + freeAt k z, add_mem hy (map_mem_supported (fun F hF => ?_) hz), projAt k z,
      map_mem_supported (fun F hF => ?_) hz, ?_, ?_⟩
    · rw [freeAt_single]
      split_ifs with hk
      · refine Finsupp.single_mem_supported _ _ ⟨?_, hi⟩
        rw [CubeFace.dim_update_none (by simp [hk]), hF.1.1]
      · exact zero_mem _
    · rw [projAt_single]
      split_ifs with hk
      · exact zero_mem _
      · refine Finsupp.single_mem_supported _ _
          ⟨⟨(CubeFace.dim_update_some_of_ne hk _).trans hF.1.1, hF.1.2⟩, fun j hj => ?_⟩
        by_cases hjk : j = k
        · subst hjk
          simp
        · rw [update_of_ne hjk]
          exact hF.2 j ((mem_insert.1 hj).resolve_left hjk)
    · rw [map_add, h1, add_assoc, add_assoc, chain_add_self, add_zero, hxy]
    · have h2 := congrArg cubeBoundary h1
      rw [cubeBoundary_cubeBoundary, map_add, hz0, zero_add] at h2
      exact h2.symm

/-- Every cycle of positive degree below the top degree is a boundary. -/
theorem ker_d_cubeBoundaryComplex {i : ℕ} (hi : i + 2 < Fintype.card ι) :
    LinearMap.ker ((cubeBoundaryComplex ι).d i) =
      LinearMap.range ((cubeBoundaryComplex ι).d (i + 1)) := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨y, hy, z, hz, h⟩ := exists_cycle_of_fixed hi univ x.2 (congrArg Subtype.val hx)
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    have h1 : z = 0 := by
      have h2 : {F ∈ cubeCells ι (i + 1) | ∀ k ∈ univ, F k = some false} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun F hF => ?_
        have h3 : F.dim = 0 := by simp [CubeFace.dim, fun k => hF.2 k (mem_univ k)]
        exact Nat.succ_ne_zero i (hF.1.1.symm.trans h3)
      rw [h2, Finsupp.supported_empty] at hz
      exact (Submodule.mem_bot _).1 hz
    rw [h1, add_zero] at h
    exact h.symm
  · rintro _ ⟨x, rfl⟩
    exact (cubeBoundaryComplex ι).d_d i x

/-- The augmented complex is exact in the degree `0`. -/
theorem ker_aug_cubeBoundaryComplex (hi : 2 ≤ Fintype.card ι) :
    LinearMap.ker (cubeBoundaryComplex ι).aug = LinearMap.range ((cubeBoundaryComplex ι).d 0) := by
  refine le_antisymm (fun x hx => ?_) ?_
  · have h0 : cubeBoundary x.1 = 0 := by
      have h1 : ∀ x ∈ cubeChains ι 0, cubeBoundary x ∈
          Finsupp.supported (ZMod 2) (ZMod 2) (∅ : Set (CubeFace ι)) := fun x hx => by
        refine map_mem_supported (fun F hF => ?_) hx
        rw [cubeBoundary_apply]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [facetsAt_single, ite_eq_right]
        · exact zero_mem _
        · intro hk
          exact Finset.notMem_empty k ((Finset.card_eq_zero.1 hF.1) ▸ by simpa using hk)
      have h2 := h1 x.1 x.2
      rw [Finsupp.supported_empty] at h2
      exact (Submodule.mem_bot _).1 h2
    obtain ⟨y, hy, z, hz, h⟩ := exists_cycle_of_fixed (by omega) univ x.2 h0
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    obtain ⟨c, rfl⟩ : ∃ c, z = Finsupp.single (fun _ => some false) c := by
      refine ⟨z fun _ => some false, Finsupp.ext fun F => ?_⟩
      by_cases hF : F = fun _ => some false
      · rw [hF, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hF]
        by_contra h3
        exact hF (funext fun k => (((Finsupp.mem_supported _ _).1 hz)
          (Finsupp.mem_support_iff.2 h3)).2 k (mem_univ k))
    have h1 : coeffSum x.1 = 0 := hx
    rw [h, map_add, coeffSum_cubeBoundary, zero_add, coeffSum,
      Finsupp.linearCombination_single, smul_eq_mul, mul_one] at h1
    rw [h1, Finsupp.single_zero, add_zero] at h
    exact h.symm
  · rintro _ ⟨x, rfl⟩
    exact (cubeBoundaryComplex ι).aug_d x

theorem surjective_aug_cubeBoundaryComplex [Nonempty ι] :
    Surjective (cubeBoundaryComplex ι).aug := by
  intro c
  have h : Finsupp.single (fun _ => some false) c ∈ cubeChains ι 0 :=
    Finsupp.single_mem_supported _ _ ⟨by simp [CubeFace.dim], Fintype.card_pos⟩
  refine ⟨⟨_, h⟩, ?_⟩
  change coeffSum (Finsupp.single _ c) = c
  rw [coeffSum, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

end TopComb.CubeColorings
