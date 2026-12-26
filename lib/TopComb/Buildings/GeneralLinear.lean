module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.BruhatCell
public import TopComb.Buildings.BruhatDecomposition
public import TopComb.CoxeterComplex.SymmetricGroup
public import TopComb.Shelling.SpanningIndex

/-!
# The building of the general linear group

Let `k` be a field, finite or infinite.

* `TopComb.glBruhatDecomposition`: the Bruhat decomposition of `GL (Fin m) k` with respect to the
  subgroup of the upper triangular matrices and the symmetric group. Here `k` may be the field with
  two elements, where the diagonal matrices do not give a Tits system. The double cosets correspond
  to the permutations (`TopComb.separatesDoubleCosets_glBruhatDecomposition`).
* `TopComb.mem_glParabolic_iff`: the maximal proper standard parabolic subgroups are the stabilizers
  of the subspaces `glFlag k i` spanned by the first `i + 1` vectors of the standard basis.
* `TopComb.exists_basis_of_isChain`: every finite chain of subspaces has a common adapted basis.
* `TopComb.nonempty_homeomorph_glBuilding`: **the complex of the building of `GL (Fin m) k` is the
  order complex of the poset of the subspaces of `k ^ m` different from `0` and `k ^ m`.**
* `TopComb.nonempty_homotopyEquiv_sphereWedge_submodule_of_field`: **the Solomon–Tits theorem for
  the general linear group over an arbitrary field.** For a vector space `V` of dimension `n + 2`
  over `k` the order complex of the poset of the subspaces different from `0` and `V` is homotopy
  equivalent to a wedge of spheres of dimension `n`, which are indexed by the strictly upper
  triangular matrices of size `n + 2`.

For a field with `q` elements there are `q ^ ((n + 2) choose 2)` such matrices. This case is also
`TopComb.nonempty_homotopyEquiv_sphereWedge_submodule`, which is proved with lexicographic
shellability.

## References

* L. Solomon, *The Steinberg character of a finite group with BN-pair*, in: Theory of Finite Groups
  (Harvard, 1968), Benjamin, 1969, 213–221.
* A. Björner, *Some combinatorial and algebraic properties of Coxeter complexes and Tits buildings*,
  Adv. Math. 52 (1984), 173–212.
* P. Abramenko and K. S. Brown, *Buildings: Theory and Applications*, Springer, 2008.
-/

@[expose] public section

open Finset TauCeti TauCeti.BraidGroup TauCeti.AbstractSimplicialComplex Matrix
open scoped ContinuousMap Pointwise

universe u

namespace TopComb

open Coxeter

/-! ### The Bruhat decomposition -/

section Bruhat

variable {k : Type u} [Field k] {m : ℕ}

/-- The double coset of a permutation matrix determines the permutation. -/
theorem eq_of_permutationGL_mem_doubleCoset {v w : Equiv.Perm (Fin m)}
    (h : permutationGL (k := k) v ∈ DoubleCoset.doubleCoset (permutationGL (k := k) w)
      (upperTriangularGroup (Fin m) k) (upperTriangularGroup (Fin m) k)) : v = w := by
  obtain ⟨x, hx, y, hy, e⟩ := DoubleCoset.mem_doubleCoset.mp h
  have hy' : y⁻¹ ∈ upperTriangularGroup (Fin m) k := inv_mem hy
  have e : permutationGL (k := k) v * y⁻¹ = x * permutationGL (k := k) w := by
    rw [e]
    group
  have hle (i : Fin m) : (v i).val ≤ (w i).val := by
    have h₁ := congrArg (fun g : GL (Fin m) k => (g : Matrix (Fin m) (Fin m) k) (v i) i) e
    simp only [coe_mul_permutationGL_apply] at h₁
    have h₂ : ((permutationGL (k := k) v * y⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) (v i) i =
        (y⁻¹ : GL (Fin m) k).1 i i := by
      rw [Units.val_mul, permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
        Matrix.submatrix_apply]
      simp
    rw [h₂] at h₁
    by_contra hlt
    rw [UpperTriangularGroup.mem_iff.mp hx (Fin.lt_def.mpr (not_le.mp hlt))] at h₁
    have h₃ := UpperTriangularGroup.diag_apply_val ⟨y⁻¹, hy'⟩ i
    exact (UpperTriangularGroup.diag ⟨y⁻¹, hy'⟩ i).ne_zero (h₃.trans h₁)
  have hsum : ∑ i : Fin m, (v i).val = ∑ i : Fin m, (w i).val :=
    (Equiv.sum_comp v fun i : Fin m => i.val).trans (Equiv.sum_comp w fun i : Fin m => i.val).symm
  exact Equiv.ext fun i => Fin.ext ((sum_eq_sum_iff_of_le fun i _ => hle i).mp hsum i (mem_univ i))

/-- The permutation that belongs to the double coset of an invertible matrix. -/
noncomputable def glPos (g : GL (Fin m) k) : Equiv.Perm (Fin m) :=
  (exists_mem_doubleCoset_permutationGL g).choose

theorem mem_doubleCoset_glPos (g : GL (Fin m) k) :
    g ∈ DoubleCoset.doubleCoset (permutationGL (k := k) (glPos g))
      (upperTriangularGroup (Fin m) k) (upperTriangularGroup (Fin m) k) :=
  (exists_mem_doubleCoset_permutationGL g).choose_spec

theorem glPos_eq_iff {g : GL (Fin m) k} {w : Equiv.Perm (Fin m)} :
    glPos g = w ↔ g ∈ DoubleCoset.doubleCoset (permutationGL (k := k) w)
      (upperTriangularGroup (Fin m) k) (upperTriangularGroup (Fin m) k) := by
  constructor
  · rintro rfl
    exact mem_doubleCoset_glPos g
  · exact fun h => eq_of_permutationGL_mem_doubleCoset (k := k) (by
      rw [← DoubleCoset.doubleCoset_eq_of_mem h,
        DoubleCoset.doubleCoset_eq_of_mem (mem_doubleCoset_glPos g)]
      exact DoubleCoset.mem_doubleCoset_self _ _ _)

variable (k m)

/-- **The Bruhat decomposition of the general linear group** over a field: the double cosets of the
subgroup of the upper triangular matrices correspond to the permutations. -/
noncomputable def glBruhatDecomposition :
    BruhatDecomposition (permCoxeterSystem m) (upperTriangularGroup (Fin m) k) :=
  { pos := glPos
    pos_eq_one_iff := fun {g} => by
      constructor
      · intro h
        have := mem_doubleCoset_glPos g
        rw [h, map_one] at this
        obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.mem_doubleCoset.mp this
        exact mul_mem (mul_mem hx (one_mem _)) hy
      · exact fun hg => glPos_eq_iff.mpr
          (DoubleCoset.mem_doubleCoset.mpr ⟨g, hg, 1, one_mem _, by simp⟩)
    pos_inv := fun g => glPos_eq_iff.mpr (by
      obtain ⟨x, hx, y, hy, e⟩ := DoubleCoset.mem_doubleCoset.mp (mem_doubleCoset_glPos g)
      refine DoubleCoset.mem_doubleCoset.mpr ⟨y⁻¹, inv_mem hy, x⁻¹, inv_mem hx, ?_⟩
      conv_lhs => rw [e]
      rw [map_inv]
      group)
    pos_mul_left := fun {p} g hp => glPos_eq_iff.mpr (by
      obtain ⟨x, hx, y, hy, e⟩ := DoubleCoset.mem_doubleCoset.mp (mem_doubleCoset_glPos g)
      refine DoubleCoset.mem_doubleCoset.mpr ⟨p * x, mul_mem hp hx, y, hy, ?_⟩
      rw [mul_assoc p, mul_assoc p, ← e])
    pos_mul_eq_or := fun {g} h {i} hg => by
      obtain ⟨x, hx, y, hy, e⟩ := DoubleCoset.mem_doubleCoset.mp (mem_doubleCoset_glPos g)
      obtain ⟨x', hx', y', hy', e'⟩ := DoubleCoset.mem_doubleCoset.mp (mem_doubleCoset_glPos h)
      rw [hg] at e
      rw [permCoxeterSystem_simple, transposition_eq_swap] at e ⊢
      have hab : (strand i).val + 1 = (strandSucc i).val := by simp
      have h₁ := permutationGL_swap_mul_mul_permutationGL_mem hab (mul_mem hy hx')
        (glPos h)
      have h₂ {z : GL (Fin m) k}
          (hz : permutationGL (k := k) (Equiv.swap (strand i) (strandSucc i)) * (y * x') *
            permutationGL (k := k) (glPos h) ∈
            DoubleCoset.doubleCoset z (upperTriangularGroup (Fin m) k)
              (upperTriangularGroup (Fin m) k)) :
          g * h ∈ DoubleCoset.doubleCoset z (upperTriangularGroup (Fin m) k)
              (upperTriangularGroup (Fin m) k) := by
        rw [← DoubleCoset.doubleCoset_eq_of_mem hz]
        exact DoubleCoset.mem_doubleCoset.mpr ⟨x, hx, y', hy', by
          conv_lhs => rw [e, e']
          group⟩
      exact h₁.imp (fun h => glPos_eq_iff.mpr (by rw [map_mul]; exact h₂ h))
        fun h => glPos_eq_iff.mpr (h₂ h)
    exists_pos_mul := fun h i => by
      obtain ⟨x, hx, y, hy, e⟩ := DoubleCoset.mem_doubleCoset.mp (mem_doubleCoset_glPos h)
      refine ⟨permutationGL (k := k) ((permCoxeterSystem m).simple i) * x⁻¹,
        glPos_eq_iff.mpr ?_, glPos_eq_iff.mpr ?_⟩
      · exact DoubleCoset.mem_doubleCoset.mpr ⟨1, one_mem _, x⁻¹, inv_mem hx, by rw [one_mul]⟩
      · refine DoubleCoset.mem_doubleCoset.mpr ⟨1, one_mem _, y, hy, ?_⟩
        conv_lhs => rw [e]
        rw [map_mul]
        group }

theorem glBruhatDecomposition_pos (g : GL (Fin m) k) :
    (glBruhatDecomposition k m).pos g = glPos g := rfl

/-- The double cosets of the subgroup of the upper triangular matrices correspond to the
permutations. -/
theorem separatesDoubleCosets_glBruhatDecomposition :
    (glBruhatDecomposition k m).SeparatesDoubleCosets := fun g h (e : glPos g = glPos h) => by
  rw [DoubleCoset.doubleCoset_eq_of_mem (mem_doubleCoset_glPos g), e]
  exact mem_doubleCoset_glPos h

/-! ### Parabolic subgroups as stabilizers -/

variable {m}

/-- The subspace of `k ^ m` that is spanned by the first `i + 1` vectors of the standard basis. -/
def glFlag (i : Fin (m - 1)) : Submodule k (Fin m → k) where
  carrier := {v | ∀ a : Fin m, i.val < a.val → v a = 0}
  zero_mem' _ _ := rfl
  add_mem' hv hw a ha := by rw [Pi.add_apply, hv a ha, hw a ha, add_zero]
  smul_mem' c v hv a ha := by rw [Pi.smul_apply, hv a ha, smul_zero]

variable {k}

theorem mem_glFlag {i : Fin (m - 1)} {v : Fin m → k} :
    v ∈ glFlag k i ↔ ∀ a : Fin m, i.val < a.val → v a = 0 := Iff.rfl

theorem single_mem_glFlag {i : Fin (m - 1)} {a : Fin m} :
    (Pi.single a 1 : Fin m → k) ∈ glFlag k i ↔ a.val ≤ i.val := by
  rw [mem_glFlag]
  constructor
  · intro h
    by_contra ha
    simpa using h a (not_le.mp ha)
  · intro h b hb
    exact Pi.single_eq_of_ne (fun e => by subst e; omega) _

/-- The stabilizer of the subspace `glFlag k i`. -/
def glFlagStabilizer (i : Fin (m - 1)) : Subgroup (GL (Fin m) k) where
  carrier := {g | ∀ v, g.1 *ᵥ v ∈ glFlag k i ↔ v ∈ glFlag k i}
  one_mem' v := by rw [Units.val_one, one_mulVec]
  mul_mem' {g h} hg hh v := by rw [Units.val_mul, ← mulVec_mulVec, hg, hh]
  inv_mem' {g} hg v := by
    rw [← hg, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]

theorem mem_glFlagStabilizer {i : Fin (m - 1)} {g : GL (Fin m) k} :
    g ∈ glFlagStabilizer i ↔ ∀ v, g.1 *ᵥ v ∈ glFlag k i ↔ v ∈ glFlag k i := Iff.rfl

theorem upperTriangularGroup_le_glFlagStabilizer (i : Fin (m - 1)) :
    upperTriangularGroup (Fin m) k ≤ glFlagStabilizer i := by
  have key {g : GL (Fin m) k} (hg : g ∈ upperTriangularGroup (Fin m) k) {v : Fin m → k}
      (hv : v ∈ glFlag k i) : g.1 *ᵥ v ∈ glFlag k i := fun a ha =>
    (sum_eq_zero fun b _ => by
      rcases lt_or_ge b a with h | h
      · rw [UpperTriangularGroup.mem_iff.mp hg h, zero_mul]
      · rw [hv b (ha.trans_le h), mul_zero] : ∑ b, g.1 a b * v b = 0)
  intro g hg v
  refine ⟨fun h => ?_, key hg⟩
  have := key (inv_mem hg) h
  rwa [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at this

theorem permutationGL_mem_glFlagStabilizer {i : Fin (m - 1)} {w : Equiv.Perm (Fin m)} :
    permutationGL (k := k) w ∈ glFlagStabilizer i ↔ w ∈ (permCoxeterSystem m).parabolic {i}ᶜ := by
  have e (v : Fin m → k) : (permutationGL (k := k) w).1 *ᵥ v = v ∘ ⇑w⁻¹ := by
    rw [permutationGL_coe, permMatrix_mulVec]
  rw [mem_parabolic_compl_singleton_iff]
  constructor
  · intro h a
    have := h (Pi.single a 1)
    have hs : (Pi.single a 1 : Fin m → k) ∘ ⇑w⁻¹ = Pi.single (w a) 1 := by
      ext b
      rw [Function.comp_apply, Pi.single_apply, Pi.single_apply]
      exact if_congr (Equiv.Perm.inv_eq_iff_eq.trans eq_comm |>.trans eq_comm) rfl rfl
    rwa [e, hs, single_mem_glFlag, single_mem_glFlag] at this
  · intro h v
    rw [e, mem_glFlag, mem_glFlag]
    have h' (a : Fin m) : i.val < (w a).val ↔ i.val < a.val := by
      rw [← not_le, ← not_le, h]
    refine ⟨fun hv a ha => ?_, fun hv a ha => hv _ ((h' _).mp ?_)⟩
    · simpa using hv (w a) ((h' a).mpr ha)
    · rwa [show w (w⁻¹ a) = a from w.apply_symm_apply a]

/-- **The maximal proper standard parabolic subgroups of the general linear group** are the
stabilizers of the subspaces spanned by the first `i + 1` vectors of the standard basis. -/
theorem mem_glParabolic_iff {i : Fin (m - 1)} {g : GL (Fin m) k} :
    g ∈ (glBruhatDecomposition k m).parabolic {i}ᶜ ↔
      ∀ v, g.1 *ᵥ v ∈ glFlag k i ↔ v ∈ glFlag k i := by
  obtain ⟨x, hx, y, hy, e⟩ := DoubleCoset.mem_doubleCoset.mp (mem_doubleCoset_glPos g)
  rw [BruhatDecomposition.mem_parabolic_iff, glBruhatDecomposition_pos,
    ← permutationGL_mem_glFlagStabilizer (k := k), ← mem_glFlagStabilizer]
  conv_rhs => rw [e]
  rw [Subgroup.mul_mem_cancel_right _ (upperTriangularGroup_le_glFlagStabilizer i hy),
    Subgroup.mul_mem_cancel_left _ (upperTriangularGroup_le_glFlagStabilizer i hx)]

end Bruhat

/-! ### Chains of subspaces -/

section Chain

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem exists_linearIndepOn_of_isChain [FiniteDimensional k V] (s : Finset (Submodule k V))
    (hs : IsChain (· ≤ ·) (s : Set (Submodule k V))) :
    ∃ S : Set V, LinearIndepOn k id S ∧ (∀ p ∈ s, p ≤ Submodule.span k (S ∩ p)) ∧
      ∀ q, (∀ p ∈ s, p ≤ q) → S ⊆ q := by
  classical
  induction s using Finset.induction_on_max_value (fun p : Submodule k V => Module.finrank k p) with
  | empty => exact ⟨∅, linearIndepOn_empty k id, by simp, by simp⟩
  | insert q s hq hmax ih =>
    rw [coe_insert] at hs
    obtain ⟨S, h₁, h₂, h₃⟩ := ih (hs.mono (Set.subset_insert _ _))
    have hle : ∀ p ∈ s, p ≤ q := fun p hp => by
      rcases hs.total (Set.mem_insert_of_mem _ hp) (Set.mem_insert _ _) with h | h
      · exact h
      · exact (Submodule.eq_of_le_of_finrank_le h (hmax p hp)).ge
    obtain ⟨S', hS', hSS', hspan, hind⟩ := exists_linearIndepOn_id_extension h₁ (h₃ q hle)
    refine ⟨S', hind, fun p hp => ?_, fun r hr => hS'.trans (hr q (mem_insert_self _ _))⟩
    rcases mem_insert.mp hp with rfl | hp
    · rwa [Set.inter_eq_left.mpr hS']
    · exact (h₂ p hp).trans (Submodule.span_mono (Set.inter_subset_inter_left _ hSS'))

/-- **Adapted bases.** For every finite chain of subspaces of a vector space of dimension `m` there
is a basis such that every member `p` of the chain is the set of the vectors whose coordinates with
the indices `≥ dim p` vanish. -/
theorem exists_basis_of_isChain {m : ℕ} [FiniteDimensional k V] (hm : Module.finrank k V = m)
    (s : Finset (Submodule k V)) (hs : IsChain (· ≤ ·) (s : Set (Submodule k V))) :
    ∃ b : Module.Basis (Fin m) k V, ∀ p ∈ s, ∃ j ≤ m, ∀ v,
      v ∈ p ↔ ∀ a : Fin m, j ≤ a.val → b.repr v a = 0 := by
  classical
  obtain ⟨S, h₁, h₂, -⟩ := exists_linearIndepOn_of_isChain (insert ⊤ s) (by
    rw [coe_insert]
    exact hs.insert fun p _ _ => .inr le_top)
  let b₀ : Module.Basis S k V := .mk h₁ (by
    have := h₂ ⊤ (mem_insert_self _ _)
    simpa using this)
  have hb₀ (x : S) : b₀ x = x := by simp [b₀]
  have := Module.Finite.finite_basis b₀
  have := Fintype.ofFinite S
  let b₁ := b₀.reindex (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b₀).symm.trans hm))
  let T (p : Submodule k V) : Finset (Fin m) := univ.filter fun i => b₁ i ∈ p
  have hT {p : Submodule k V} (hp : p ∈ s) (v : V) :
      v ∈ p ↔ ∀ i ∉ T p, b₁.repr v i = 0 := by
    have e : p = Submodule.span k (b₁ '' (T p)) := by
      refine le_antisymm ((h₂ p (mem_insert_of_mem hp)).trans (Submodule.span_mono ?_))
        (Submodule.span_le.mpr ?_)
      · rintro x ⟨hx, hxp⟩
        refine ⟨Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis b₀).symm.trans hm) ⟨x, hx⟩,
          ?_, ?_⟩
        · simpa [T, b₁, hb₀] using hxp
        · simp [b₁, hb₀]
      · rintro _ ⟨i, hi, rfl⟩
        exact (mem_filter.mp (mem_coe.mp hi)).2
    conv_lhs => rw [e]
    rw [Module.Basis.mem_span_image]
    exact ⟨fun h i hi => by_contra fun h' => hi (h (Finsupp.mem_support_iff.mpr h')),
      fun h i hi => by_contra fun h' => Finsupp.mem_support_iff.mp hi (h i h')⟩
  obtain ⟨σ, hσ⟩ := exists_perm_of_isChain (s := s.image T) (by
    intro x hx y hy _
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨q, hq, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    exact (hs.total (mem_coe.mpr hp) (mem_coe.mpr hq)).imp
      (fun h i hi => mem_filter.mpr ⟨mem_univ i, h (mem_filter.mp hi).2⟩)
      fun h i hi => mem_filter.mpr ⟨mem_univ i, h (mem_filter.mp hi).2⟩)
  refine ⟨b₁.reindex σ.symm, fun p hp => ⟨(T p).card, by simpa using card_le_univ (T p),
    fun v => (hT hp v).trans ?_⟩⟩
  have := hσ (T p) (mem_image_of_mem T hp)
  simp only [Module.Basis.repr_reindex_apply, Equiv.symm_symm]
  refine ⟨fun h a ha => h _ fun h' => ?_, fun h i hi => ?_⟩
  · exact absurd ((this a).mp h') (not_lt.mpr ha)
  · obtain ⟨a, rfl⟩ := σ.surjective i
    exact h a (not_lt.mp fun h' => hi ((this a).mpr h'))

end Chain

/-! ### The complex of the building and the subspaces -/

section Complex

variable {k : Type u} [Field k] {m : ℕ}

theorem mulVec_inv_mulVec (g : GL (Fin m) k) (v : Fin m → k) : g.1 *ᵥ (g⁻¹).1 *ᵥ v = v := by
  rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]

theorem inv_mulVec_mulVec (g : GL (Fin m) k) (v : Fin m → k) : (g⁻¹).1 *ᵥ g.1 *ᵥ v = v := by
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

theorem mem_map_glFlag {i : Fin (m - 1)} {g : GL (Fin m) k} {v : Fin m → k} :
    v ∈ (glFlag k i).map g.1.mulVecLin ↔ (g⁻¹).1 *ᵥ v ∈ glFlag k i := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [mulVecLin_apply, inv_mulVec_mulVec]
  · exact fun h => ⟨_, h, mulVec_inv_mulVec g v⟩

/-- The subspace `g (glFlag k i)` of `k ^ m`, which is different from `0` and `k ^ m`. -/
def glSubspace (i : Fin (m - 1)) (g : GL (Fin m) k) :
    {U : Submodule k (Fin m → k) // U ≠ ⊥ ∧ U ≠ ⊤} :=
  ⟨(glFlag k i).map g.1.mulVecLin, fun h => by
    have h₁ : g.1 *ᵥ Pi.single (⟨0, by have := i.isLt; omega⟩ : Fin m) 1 ∈
        (glFlag k i).map g.1.mulVecLin :=
      mem_map_glFlag.mpr (by
        rw [inv_mulVec_mulVec, single_mem_glFlag]
        exact Nat.zero_le _)
    rw [h, Submodule.mem_bot] at h₁
    have h₂ := inv_mulVec_mulVec g (Pi.single (⟨0, by have := i.isLt; omega⟩ : Fin m) 1)
    rw [h₁, mulVec_zero] at h₂
    exact one_ne_zero (α := k) ((Pi.single_eq_same _ _).symm.trans (congrFun h₂.symm _)),
  fun h => by
    have h₁ : g.1 *ᵥ Pi.single (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin m) 1 ∈
        (glFlag k i).map g.1.mulVecLin :=
      h ▸ Submodule.mem_top
    rw [mem_map_glFlag, inv_mulVec_mulVec, single_mem_glFlag] at h₁
    exact absurd h₁ (by simp)⟩

theorem mem_glSubspace {i : Fin (m - 1)} {g : GL (Fin m) k} {v : Fin m → k} :
    v ∈ (glSubspace i g).1 ↔ (g⁻¹).1 *ᵥ v ∈ glFlag k i := mem_map_glFlag

theorem glFlag_strictMono : StrictMono (glFlag k (m := m)) := fun i j hij => by
  refine lt_of_le_not_ge (fun v hv a ha => hv a ((Fin.lt_def.mp hij).trans ha)) fun h => ?_
  let a : Fin m := ⟨j.val, by have := j.isLt; omega⟩
  have := h ((single_mem_glFlag (a := a)).mpr le_rfl)
  exact absurd (single_mem_glFlag.mp this) (not_le.mpr hij)

theorem glSubspace_eq_iff (i j : Fin (m - 1)) (g h : GL (Fin m) k) :
    glSubspace i g = glSubspace j h ↔
      i = j ∧ QuotientGroup.leftRel ((glBruhatDecomposition k m).parabolic {i}ᶜ) g h := by
  have key {i j : Fin (m - 1)} {g h : GL (Fin m) k} (e : glSubspace i g = glSubspace j h) :
      ¬ i < j := fun hij => by
    have hF : glFlag k j = (glFlag k i).map (h⁻¹ * g).1.mulVecLin := by
      ext v
      rw [mem_map_glFlag, _root_.mul_inv_rev, inv_inv, Units.val_mul, ← mulVec_mulVec,
        ← mem_glSubspace, e, mem_glSubspace, inv_mulVec_mulVec]
    have h₁ := Submodule.finrank_lt_finrank_of_lt (glFlag_strictMono (k := k) hij)
    rw [hF] at h₁
    exact absurd (Submodule.finrank_map_le _ _) (not_le.mpr h₁)
  rw [QuotientGroup.leftRel_apply, mem_glParabolic_iff]
  constructor
  · intro e
    obtain rfl : i = j := le_antisymm (not_lt.mp (key e.symm)) (not_lt.mp (key e))
    refine ⟨rfl, fun v => ?_⟩
    rw [Units.val_mul, ← mulVec_mulVec, ← mem_glSubspace, e, mem_glSubspace, inv_mulVec_mulVec]
  · rintro ⟨rfl, e⟩
    refine Subtype.ext (Submodule.ext fun v => ?_)
    have := e (h⁻¹.1 *ᵥ v)
    rw [Units.val_mul, ← mulVec_mulVec, mulVec_inv_mulVec] at this
    exact (mem_glSubspace.trans this).trans mem_glSubspace.symm

theorem glSubspace_le_or_le (g : GL (Fin m) k) (i j : Fin (m - 1)) :
    glSubspace i g ≤ glSubspace j g ∨ glSubspace j g ≤ glSubspace i g :=
  (le_total i j).imp
    (fun h => Submodule.map_mono (glFlag_strictMono.monotone h))
    fun h => Submodule.map_mono (glFlag_strictMono.monotone h)

/-- Every finite chain of proper nonzero subspaces belongs to the flag `g (glFlag k i)` of some
matrix `g`. -/
theorem exists_glSubspace_eq {s : Finset {U : Submodule k (Fin m → k) // U ≠ ⊥ ∧ U ≠ ⊤}}
    (hs : IsChain (· ≤ ·) (s : Set {U : Submodule k (Fin m → k) // U ≠ ⊥ ∧ U ≠ ⊤})) :
    ∃ g, ∀ p ∈ s, ∃ i, glSubspace i g = p := by
  obtain ⟨b, hb⟩ := exists_basis_of_isChain (k := k) (m := m) (by simp)
    (s.map (.subtype _)) (by
      intro x hx y hy _
      obtain ⟨p, hp, rfl⟩ := mem_map.mp (mem_coe.mp hx)
      obtain ⟨q, hq, rfl⟩ := mem_map.mp (mem_coe.mp hy)
      exact hs.total (mem_coe.mpr hp) (mem_coe.mpr hq))
  let g : GL (Fin m) k := Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv b.equivFun)
  have hg (v : Fin m → k) : g.1 *ᵥ v = b.repr v := by
    have : (Matrix.GeneralLinearGroup.toLin g : _ → Fin m → k) v = b.equivFun v := by
      rw [MulEquiv.apply_symm_apply]
      rfl
    rwa [Matrix.GeneralLinearGroup.toLin_apply, mulVecLin_apply] at this
  refine ⟨g⁻¹, fun p hp => ?_⟩
  obtain ⟨j, hj, h⟩ := hb p.1 (mem_map_of_mem _ hp)
  have hj₀ : j ≠ 0 := by
    rintro rfl
    refine p.2.1 (Submodule.eq_bot_iff _ |>.mpr fun v hv => ?_)
    exact b.repr.map_eq_zero_iff.mp (Finsupp.ext fun a => (h v).mp hv a (Nat.zero_le _))
  have hj₁ : j ≠ m := by
    rintro rfl
    exact p.2.2 (Submodule.eq_top_iff'.mpr fun v => (h v).mpr fun a ha =>
      absurd a.isLt (not_lt.mpr ha))
  refine ⟨⟨j - 1, by omega⟩, Subtype.ext (Submodule.ext fun v => ?_)⟩
  rw [mem_glSubspace, inv_inv, hg, h, mem_glFlag]
  exact forall_congr' fun a => imp_congr_left (by simp only; omega)

variable (k m)

/-- **The complex of the building of `GL (Fin m) k`** is the order complex of the poset of the
subspaces of `k ^ m` different from `0` and `k ^ m`. -/
theorem nonempty_homeomorph_glBuilding :
    Nonempty ((glBruhatDecomposition k m).building.complex.Realization ≃ₜ
      (orderComplex {U : Submodule k (Fin m → k) // U ≠ ⊥ ∧ U ≠ ⊤}).Realization) := by
  obtain ⟨e⟩ := (glBruhatDecomposition k m).nonempty_homeomorph_cosetComplex
  obtain ⟨e'⟩ := ChamberSystem.nonempty_homeomorph_orderComplex
    (glSubspace_eq_iff (k := k) (m := m)) glSubspace_le_or_le fun _ _ => exists_glSubspace_eq
  exact ⟨e.symm.trans e'⟩

/-! ### The Solomon–Tits theorem -/

/-- The longest element of the symmetric group is the reversal of the order. -/
theorem isLongest_revPerm : (permCoxeterSystem m).IsLongest Fin.revPerm := by
  refine (descentSet_eq_univ_iff _).mp (Set.eq_univ_of_forall fun i => ?_)
  rw [mem_descentSet, isRightDescent_permCoxeterSystem_iff]
  simp only [Fin.revPerm_apply, Fin.lt_def, Fin.val_rev, val_strand, val_strandSucc]
  omega

/-- The chambers opposite to the standard flag correspond to the strictly upper triangular
matrices. -/
noncomputable def glOppositeEquiv :
    {c : GL (Fin m) k ⧸ upperTriangularGroup (Fin m) k //
      (glBruhatDecomposition k m).building.dist (1 : GL (Fin m) k) c = Fin.revPerm} ≃
        ({p : Fin m × Fin m // p.1 < p.2} → k) :=
  ((Equiv.subtypeEquivRight fun c => by
    induction c using QuotientGroup.induction_on with | _ g
    rw [BruhatDecomposition.building_dist, inv_one, one_mul, glBruhatDecomposition_pos,
      glPos_eq_iff, mem_bruhatCell_iff]
    constructor
    · intro h
      obtain ⟨j, hj, b, hb, rfl⟩ := (mem_doubleCoset_permutationGL_iff _).mp h
      exact ⟨j, hj, QuotientGroup.eq.mpr (by rwa [inv_mul_cancel_left])⟩
    · rintro ⟨j, hj, e⟩
      exact (mem_doubleCoset_permutationGL_iff _).mpr
        ⟨j, hj, _, QuotientGroup.eq.mp e, (mul_inv_cancel_left _ _).symm⟩ :
      {c : GL (Fin m) k ⧸ upperTriangularGroup (Fin m) k //
        (glBruhatDecomposition k m).building.dist (1 : GL (Fin m) k) c = Fin.revPerm} ≃
          bruhatCell k (Fin.revPerm : Equiv.Perm (Fin m))).trans
    (unitriangularInversionGroupEquivBruhatCell k _).symm).trans
    ((unitriangularInversionGroupEquivFun k _).trans
      (Equiv.arrowCongr (Equiv.subtypeEquivRight fun p => by
        rw [Finset.mem_inversions]
        simp) (Equiv.refl k)))

/-- **The Solomon–Tits theorem for the general linear group over an arbitrary field.** Let `V` be a
vector space of dimension `n + 2` over a field `k`. The order complex of the poset of the subspaces
different from `0` and `V` is homotopy equivalent to a wedge of `n`-dimensional spheres, which are
indexed by the functions from the set of the pairs `i < j` in `Fin (n + 2)` to `k`, that is, by the
strictly upper triangular matrices of size `n + 2`. For a field with `q` elements their number is
`q ^ ((n + 2) (n + 1) / 2)`. -/
theorem nonempty_homotopyEquiv_sphereWedge_submodule_of_field {V : Type*} [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {n : ℕ} (hn : Module.finrank k V = n + 2) :
    Nonempty ((orderComplex {U : Submodule k V // U ≠ ⊥ ∧ U ≠ ⊤}).Realization ≃ₕ
      TopCat.sphereWedge.{u}
        fun _ : ({p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2} → k) => n) := by
  classical
  let e : V ≃ₗ[k] (Fin (n + 2) → k) := LinearEquiv.ofFinrankEq _ _ (by simpa using hn)
  let o : {U : Submodule k V // U ≠ ⊥ ∧ U ≠ ⊤} ≃o
      {U : Submodule k (Fin (n + 2) → k) // U ≠ ⊥ ∧ U ≠ ⊤} :=
    { toEquiv := (Submodule.orderIsoMapComap e).toEquiv.subtypeEquiv fun U =>
        and_congr (map_eq_bot_iff (Submodule.orderIsoMapComap e)).not.symm
          (map_eq_top_iff (Submodule.orderIsoMapComap e)).not.symm
      map_rel_iff' := (Submodule.orderIsoMapComap e).map_rel_iff }
  obtain ⟨φ⟩ := nonempty_homeomorph_glBuilding k (n + 2)
  obtain ⟨ψ⟩ := (glBruhatDecomposition k (n + 2)).building
    |>.nonempty_homotopyEquiv_sphereWedge_of_isLongest.{u, 0, 0} (n := n) (by simp)
      (isLongest_revPerm (n + 2)) (1 : GL (Fin (n + 2)) k)
  obtain ⟨χ⟩ := nonempty_sphereWedge_homeomorph (glOppositeEquiv k (n + 2)) fun _ => n
  exact ⟨((Nerve.orderComplexHomeomorphOfOrderIso o).trans φ.symm).toHomotopyEquiv.trans
    (ψ.trans χ.toHomotopyEquiv)⟩

end Complex

end TopComb
