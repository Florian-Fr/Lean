module

public import TopComb.FramedManifolds.Signature
public import TopComb.InvolutionSignature.Gluing

@[expose] public section

/-!
# Cutting the form of an involution

Let `T` be an involution of a space `X`, `fin` an invariant open set and `μ` an invariant functional
on `Hⁿ(X, fin; ℝ)`, `n = 2m`. The form `(x, y) ↦ μ(x ⌣ T^*y)` on `Hᵐ(X, fin; ℝ)`
(`TopComb.InvolutionSignature.Cut.totalForm`) is compared with a form on the classes of an invariant
open set `part ⊇ fin` (`TopComb.InvolutionSignature.Cut.partForm`), for an open set `low` such that
`low`, `T(low)` and `part` cover `X`.

The classes `(x, v)` of `Hᵐ(X, fin) ⊕ Hᵐ(part, (low ∪ fin) ∩ part)` that come from one class of
`(X, low ∪ fin)` form an isotropic subspace for the difference of the two forms, and every class
orthogonal to it lies in its sum with the radical. So the two forms have the same index
(`TopComb.InvolutionSignature.Cut.quadIndex_totalForm_eq`). The proof uses a duality in an open set
`core` and the injectivity of the restriction from `low ∪ part` to `core`
(`TopComb.InvolutionSignature.Cut.Detects`), which holds if `low ∪ part` can be deformed in itself
into `core` (`TopComb.InvolutionSignature.Cut.detects_of_homotopy`).

The statement is a form of the additivity of the index used in Bredon, *Introduction to Compact
Transformation Groups*, Section VI.8.
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti Module
open TopComb.FramedManifolds

namespace TopComb.InvolutionSignature

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Subspaces that are maximal isotropic up to the radical**: let `β` be a symmetric bilinear form
that vanishes on the subspace `L`, and let every vector orthogonal to `L` be the sum of a vector of
`L` and of a vector of the radical. Then `β` has index `0`. -/
theorem quadIndex_eq_zero_of_isotropic_sup_radical [FiniteDimensional ℝ V]
    (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ a b, β a b = β b a) (L : Submodule ℝ V)
    (hL : ∀ a ∈ L, β a a = 0)
    (hβ : ∀ a, (∀ b ∈ L, β a b = 0) → ∃ l ∈ L, ∀ b, β (a - l) b = 0) :
    quadIndex (LinearMap.BilinMap.toQuadraticMap β) = 0 := by
  let R : Submodule ℝ V := LinearMap.ker β
  have hR {r : V} (hr : r ∈ R) (b : V) : β r b = 0 := LinearMap.congr_fun hr b
  refine quadIndex_eq_zero_of_orthogonal (L := L ⊔ R) ?_ β ?_ ?_
  · intro x hx
    obtain ⟨l, hl, r, hr, rfl⟩ := Submodule.mem_sup.1 hx
    change β (l + r) (l + r) = 0
    rw [map_add β, LinearMap.add_apply, hR hr, map_add, hL l hl, hs l r, hR hr]
    simp
  · intro a ha
    obtain ⟨l, hl, h⟩ := hβ a fun b hb ↦ ha b (Submodule.mem_sup_left hb)
    refine Submodule.mem_sup.2 ⟨l, hl, a - l, ?_, add_sub_cancel _ _⟩
    exact LinearMap.ext h
  · intro b hb a
    have h : β b a = 0 := by
      have h₀ : β b b = 0 := (QuadraticMap.mem_radical_iff'.1 hb).1
      have h₁ : β (b + a) (b + a) = β a a := (QuadraticMap.mem_radical_iff'.1 hb).2 a
      rw [map_add β, LinearMap.add_apply, map_add, map_add, h₀, hs a b] at h₁
      linarith
    exact ⟨(hs a b).trans h, h⟩

end Algebra

/-- **Cut data** for an involution `T` of `X`: open sets `low`, `T(low)` and `part` that cover `X`,
where `part` is invariant and contains a neighbourhood `fin` of infinity, and an open set `core`
disjoint from `T(low)` and `fin`. -/
structure Cut (X : Type) [TopologicalSpace X] where
  /-- the involution -/
  T : C(X, X)
  invol : ∀ x, T (T x) = x
  /-- the neighbourhood of infinity -/
  fin : Set X
  isOpen_fin : IsOpen fin
  mapsTo_fin : MapsTo T fin fin
  /-- the lower part of `X` -/
  low : Set X
  isOpen_low : IsOpen low
  /-- the invariant part of `X` where `low` and `T(low)` meet -/
  part : Set X
  isOpen_part : IsOpen part
  mapsTo_part : MapsTo T part part
  fin_subset : fin ⊆ part
  cover : ∀ x, x ∈ low ∨ T x ∈ low ∨ x ∈ part
  /-- the set in which the classes are detected -/
  core : Set X
  isOpen_core : IsOpen core
  core_disj_fin : ∀ x ∈ core, x ∉ fin
  core_disj_up : ∀ x ∈ core, T x ∉ low

namespace Cut

variable {X : Type} [TopologicalSpace X] (c : Cut X) {k : Type} [CommRing k] {m n j : ℕ}

/-- The union of `low` and `fin`. -/
def lowFin : Set X := c.low ∪ c.fin

/-- The union of `T(low)` and `fin`. -/
def upFin : Set X := c.T ⁻¹' c.low ∪ c.fin

theorem isOpen_lowFin : IsOpen c.lowFin := c.isOpen_low.union c.isOpen_fin

theorem isOpen_upFin : IsOpen c.upFin := (c.isOpen_low.preimage c.T.continuous).union c.isOpen_fin

/-- The involution maps `low ∪ fin` to `T(low) ∪ fin`. -/
theorem mapsTo_lowFin : MapsTo c.T c.lowFin c.upFin := by
  rintro x (hx | hx)
  · exact .inl (by rwa [mem_preimage, c.invol])
  · exact .inr (c.mapsTo_fin hx)

/-- The involution maps `T(low) ∪ fin` to `low ∪ fin`. -/
theorem mapsTo_upFin : MapsTo c.T c.upFin c.lowFin := by
  rintro x (hx | hx)
  · exact .inl hx
  · exact .inr (c.mapsTo_fin hx)

/-- The union of `low`, `T(low)` and `fin`. -/
def both : Set X := c.lowFin ∪ c.upFin

theorem both_subset : c.both ⊆ c.lowFin ∪ c.upFin := subset_rfl

theorem trace_both_subset (G : Set X) :
    trace G c.both ⊆ trace G c.lowFin ∪ trace G c.upFin := subset_rfl

theorem isOpen_both : IsOpen c.both := c.isOpen_lowFin.union c.isOpen_upFin

theorem fin_subset_lowFin : c.fin ⊆ c.lowFin := subset_union_right

theorem fin_subset_upFin : c.fin ⊆ c.upFin := subset_union_right

theorem fin_subset_both : c.fin ⊆ c.both := c.fin_subset_lowFin.trans subset_union_left

/-- The complement of `low ∪ T(low) ∪ fin` lies in `part`. -/
theorem compl_both_subset : c.bothᶜ ⊆ c.part := by
  intro x hx
  rcases c.cover x with h | h | h
  · exact absurd (.inl (.inl h)) hx
  · exact absurd (.inr (.inl h)) hx
  · exact h

/-- The set `low ∪ part`. -/
def side : Set X := c.low ∪ c.part

theorem isOpen_side : IsOpen c.side := c.isOpen_low.union c.isOpen_part

/-- The set `core` lies in `low ∪ part`. -/
theorem core_subset_side : c.core ⊆ c.side := fun x hx ↦
  (c.cover x).imp_right fun h ↦ h.resolve_left (c.core_disj_up x hx)

theorem lowFin_subset_side : c.lowFin ⊆ c.side := union_subset_union_right _ c.fin_subset

theorem part_subset_side : c.part ⊆ c.side := subset_union_right

/-- The set `T(low) ∪ fin` does not meet the subsets of `core`. -/
theorem upFin_subset_compl {K : Set X} (hK : K ⊆ c.core) : c.upFin ⊆ Kᶜ := by
  rintro x (hx | hx) h
  · exact c.core_disj_up x (hK h) hx
  · exact c.core_disj_fin x (hK h) hx

/-- **Detection**: a class of `low ∪ part` of degree `m` that vanishes on `core` is zero. -/
def Detects (k : Type) [CommRing k] (m : ℕ) : Prop :=
  ∀ a : AbsH k c.side m, absPull (inclOf c.core_subset_side) m a = 0 → a = 0

/-- If `low ∪ part` can be deformed in itself into `core`, then `core` detects its classes. -/
theorem detects_of_homotopy (g : C(c.side, c.side))
    (H : (ContinuousMap.id c.side).Homotopy g) (hg : ∀ x, (g x : X) ∈ c.core) (m : ℕ) :
    c.Detects k m := by
  intro a ha
  let g' : C(c.side, c.core) := ⟨fun x ↦ ⟨g x, hg x⟩, by fun_prop⟩
  have h₁ : g = (inclOf c.core_subset_side).comp g' := by ext x; rfl
  have h₂ := LinearMap.congr_fun (absPull_eq_of_homotopy (k := k) H m) a
  rw [absPull_id, h₁, ← absPull_absPull, ha, map_zero] at h₂
  exact h₂

/-- The involution on `part`. -/
def partMap : C(c.part, c.part) := ⟨fun x ↦ ⟨c.T x.1, c.mapsTo_part x.2⟩, by fun_prop⟩

variable {c} in
theorem mapsTo_partMap {A B : Set X} (hf : MapsTo c.T A B) :
    MapsTo c.partMap (trace c.part A) (trace c.part B) := fun _ hx ↦ hf hx

theorem isOpen_trace_lowFin (G : Set X) : IsOpen (trace G c.lowFin) :=
  c.isOpen_lowFin.preimage continuous_subtype_val

theorem isOpen_trace_upFin (G : Set X) : IsOpen (trace G c.upFin) :=
  c.isOpen_upFin.preimage continuous_subtype_val

/-- **The form of the involution** on `Hᵐ(X, fin; k)`: `(x, y) ↦ μ(x ⌣ T^*y)`. -/
def totalForm (h : m + m = n) (μ : PairH k X c.fin n →ₗ[k] k) :
    PairH k X c.fin m →ₗ[k] PairH k X c.fin m →ₗ[k] k :=
  ((pairCup c.fin h).compl₂ (pairPull c.T c.mapsTo_fin m)).compr₂ μ

/-- **The form of the part**: `(v, w) ↦ μ(v ⌣ T^*w)` on
`Hᵐ(part, (low ∪ fin) ∩ part; k)`. The product is a class of `part` relative to the open set
`low ∪ T(low) ∪ fin`, and has a value because this set and `part` cover `X`. -/
def partForm (h : m + m = n) (μ : PairH k X c.fin n →ₗ[k] k) :
    PairH k c.part (trace c.part c.lowFin) m →ₗ[k]
      PairH k c.part (trace c.part c.lowFin) m →ₗ[k] k :=
  ((relCup (c.isOpen_trace_lowFin c.part) (c.isOpen_trace_upFin c.part)
    (c.trace_both_subset c.part) h).compl₂
      (pairPull c.partMap (mapsTo_partMap c.mapsTo_upFin) m)).compr₂
        (localValue μ c.fin_subset_both c.isOpen_both c.isOpen_part c.compl_both_subset)

theorem totalForm_apply (h : m + m = n) (μ : PairH k X c.fin n →ₗ[k] k)
    (x y : PairH k X c.fin m) :
    c.totalForm h μ x y = μ (pairCup c.fin h x (pairPull c.T c.mapsTo_fin m y)) := rfl

theorem partForm_apply (h : m + m = n) (μ : PairH k X c.fin n →ₗ[k] k)
    (v w : PairH k c.part (trace c.part c.lowFin) m) :
    c.partForm h μ v w = localValue μ c.fin_subset_both c.isOpen_both c.isOpen_part
      c.compl_both_subset (relCup (c.isOpen_trace_lowFin c.part)
        (c.isOpen_trace_upFin c.part) (c.trace_both_subset c.part) h v
          (pairPull c.partMap (mapsTo_partMap c.mapsTo_upFin) m w)) := rfl

/-- The restriction to `part` commutes with the involution. -/
theorem pairPull_partMap_toOpen {A B : Set X} (hf : MapsTo c.T A B) (a : PairH k X B m) :
    pairPull c.partMap (mapsTo_partMap hf) m (toOpen c.part B m a) =
      toOpen c.part A m (pairPull c.T hf m a) := by
  unfold toOpen
  rw [pairPull_pairPull, pairPull_pairPull]
  exact LinearMap.congr_fun (pairPull_congr rfl _ _ m) a

/-- **Isotropy**: the two forms agree on the restrictions of the classes of `(X, low ∪ fin)`. -/
theorem partForm_toOpen (h : m + m = n) (μ : PairH k X c.fin n →ₗ[k] k)
    (z w : PairH k X c.lowFin m) :
    c.partForm h μ (toOpen c.part c.lowFin m z) (toOpen c.part c.lowFin m w) =
      c.totalForm h μ (res c.fin_subset_lowFin m z) (res c.fin_subset_lowFin m w) := by
  have h₁ := pairPull_relCup (c.isOpen_trace_lowFin c.part) (c.isOpen_trace_upFin c.part)
    (c.trace_both_subset c.part) c.isOpen_lowFin c.isOpen_upFin c.both_subset h (inclMap c.part)
    (mapsTo_inclMap _ _) (mapsTo_inclMap _ _) (mapsTo_inclMap _ _) z
    (pairPull c.T c.mapsTo_upFin m w)
  rw [partForm_apply, c.pairPull_partMap_toOpen c.mapsTo_upFin]
  refine (congrArg _ h₁.symm).trans ((localValue_toOpen _ _ _ _ _ _).trans ?_)
  rw [totalForm_apply, res_relCup c.isOpen_fin c.isOpen_fin subset_union_left _ _ _ h
    c.fin_subset_lowFin c.fin_subset_upFin, relCup_self, res_pairPull, pairPull_res]

/-- The map `T^*` is an involution on relative classes. -/
theorem pairPull_T_T {A B D : Set X} (hf : MapsTo c.T A B) (hg : MapsTo c.T B D) (hAD : A ⊆ D)
    (a : PairH k X D m) : pairPull c.T hf m (pairPull c.T hg m a) = res hAD m a :=
  (pairPull_pairPull _ _ _ _ _ _).trans (LinearMap.congr_fun
    (pairPull_congr (ContinuousMap.ext c.invol) _ _ m) a)

/-- The form of the involution is symmetric in even degrees. -/
theorem totalForm_comm (h : m + m = n) (μ : PairH k X c.fin n →ₗ[k] k)
    (hμ : ∀ a, μ (pairPull c.T c.mapsTo_fin n a) = μ a) (hm : Even m) (x y : PairH k X c.fin m) :
    c.totalForm h μ x y = c.totalForm h μ y x := by
  have h₁ : (-1 : ℤ) ^ (m * m) = 1 := (hm.mul_left m).neg_one_pow
  rw [totalForm_apply, ← hμ, pairPull_pairCup, c.pairPull_T_T _ _ subset_rfl, res_self,
    totalForm_apply, ← relCup_self c.isOpen_fin subset_union_left,
    ← relCup_self c.isOpen_fin subset_union_left,
    relCup_comm c.isOpen_fin c.isOpen_fin subset_union_left subset_union_left h h, h₁, one_smul]

theorem mapsTo_both : MapsTo c.T c.both c.both := by
  rintro x (hx | hx)
  · exact .inr (c.mapsTo_lowFin hx)
  · exact .inl (c.mapsTo_upFin hx)

/-- The map `T^*` is an involution on the relative classes of `part`. -/
theorem pairPull_partMap_partMap {A B D : Set X} (hf : MapsTo c.T A B) (hg : MapsTo c.T B D)
    (hAD : A ⊆ D) (a : PairH k c.part (trace c.part D) m) :
    pairPull c.partMap (mapsTo_partMap hf) m (pairPull c.partMap (mapsTo_partMap hg) m a) =
      res (trace_mono c.part hAD) m a := by
  rw [pairPull_pairPull]
  exact LinearMap.congr_fun (pairPull_congr (ContinuousMap.ext fun x ↦
    Subtype.ext (c.invol x.1)) _ (mapsTo_id_of_subset (trace_mono c.part hAD)) m) a

/-- The values of the functional are invariant under the involution. -/
theorem localValue_partMap (μ : PairH k X c.fin n →ₗ[k] k)
    (hμ : ∀ a, μ (pairPull c.T c.mapsTo_fin n a) = μ a)
    (a : PairH k c.part (trace c.part c.both) n) :
    localValue μ c.fin_subset_both c.isOpen_both c.isOpen_part c.compl_both_subset
        (pairPull c.partMap (mapsTo_partMap c.mapsTo_both) n a) =
      localValue μ c.fin_subset_both c.isOpen_both c.isOpen_part c.compl_both_subset a := by
  obtain ⟨a, rfl⟩ := (bijective_toOpen c.isOpen_part c.isOpen_both c.compl_both_subset n).2 a
  rw [c.pairPull_partMap_toOpen c.mapsTo_both, localValue_toOpen, localValue_toOpen,
    res_pairPull, ← hμ (res _ n a), pairPull_res]

/-- The form of the part is symmetric in even degrees. -/
theorem partForm_comm (h : m + m = n) (μ : PairH k X c.fin n →ₗ[k] k)
    (hμ : ∀ a, μ (pairPull c.T c.mapsTo_fin n a) = μ a) (hm : Even m)
    (v w : PairH k c.part (trace c.part c.lowFin) m) :
    c.partForm h μ v w = c.partForm h μ w v := by
  have h₁ : (-1 : ℤ) ^ (m * m) = 1 := (hm.mul_left m).neg_one_pow
  have h₂ : trace c.part c.both ⊆ trace c.part c.upFin ∪ trace c.part c.lowFin :=
    (c.trace_both_subset c.part).trans (union_comm _ _).subset
  rw [partForm_apply, ← c.localValue_partMap μ hμ, pairPull_relCup (c.isOpen_trace_upFin c.part)
    (c.isOpen_trace_lowFin c.part) h₂ _ _ _ h _ (mapsTo_partMap c.mapsTo_upFin)
    (mapsTo_partMap c.mapsTo_lowFin) (mapsTo_partMap c.mapsTo_both),
    c.pairPull_partMap_partMap c.mapsTo_lowFin c.mapsTo_upFin subset_rfl, res_self, partForm_apply,
    relCup_comm (c.isOpen_trace_lowFin c.part) (c.isOpen_trace_upFin c.part)
      (c.trace_both_subset c.part) h₂ h h, h₁, one_smul]

/-- The functional on the classes of `core` with compact support is the restriction of the
functional on the classes of `side`. -/
theorem localValue_core [T2Space X] (h : m + m = n) (μ : PairH k X c.fin n →ₗ[k] k)
    (K : TopologicalSpace.Compacts X) (hK : (K : Set X) ⊆ c.core)
    (a : PairH k X (K : Set X)ᶜ m) (y : AbsH k c.side m) :
    localValue μ (c.fin_subset_upFin.trans (c.upFin_subset_compl hK))
        K.isCompact.isClosed.isOpen_compl c.isOpen_core ((compl_compl _).subset.trans hK)
        (cupPull _ (ContinuousMap.id _) h (toOpen c.core _ _ a)
          (absPull (inclOf c.core_subset_side) m y)) =
      localValue μ (c.fin_subset_upFin.trans (c.upFin_subset_compl hK))
        K.isCompact.isClosed.isOpen_compl c.isOpen_side
        (((compl_compl _).subset.trans hK).trans c.core_subset_side)
        (cupPull _ (ContinuousMap.id _) h (toOpen c.side _ _ a) y) := by
  rw [← shrink_toOpen c.core_subset_side, ← shrink_cupPull]
  exact localValue_shrink μ _ _ c.isOpen_core _ c.isOpen_side c.core_subset_side _

/-- **Large isotropic subspace**: a pair of classes orthogonal to the restrictions of the classes of
`(X, low ∪ fin)` is such a restriction, up to classes with image zero in the cohomology of `X`. -/
theorem exists_of_orthogonal [T2Space X] (h : (j + 1) + (j + 1) = n)
    (μ : PairH k X c.fin n →ₗ[k] k)
    (hD : c.Detects k (j + 1)) (hP : ∀ κ : AbsH k c.core (j + 1),
      (∀ (K : TopologicalSpace.Compacts X) (hK : (K : Set X) ⊆ c.core)
        (a : PairH k X (K : Set X)ᶜ (j + 1)),
        localValue μ (c.fin_subset_upFin.trans (c.upFin_subset_compl hK))
          K.isCompact.isClosed.isOpen_compl c.isOpen_core ((compl_compl _).subset.trans hK)
          (cupPull _ (ContinuousMap.id _) h (toOpen c.core _ _ a) κ) = 0) → κ = 0)
    (x : PairH k X c.fin (j + 1)) (v : PairH k c.part (trace c.part c.lowFin) (j + 1))
    (H : ∀ z : PairH k X c.lowFin (j + 1),
      c.totalForm h μ x (res c.fin_subset_lowFin _ z) = c.partForm h μ v (toOpen c.part _ _ z)) :
    ∃ z : PairH k X c.lowFin (j + 1), toOpen c.part _ _ z = v ∧
      toAbs _ _ (res c.fin_subset_lowFin _ z) = toAbs _ _ x := by
  obtain ⟨v, rfl⟩ := (bijective_shrink c.isOpen_part c.isOpen_lowFin c.part_subset_side
    (fun y hy ↦ hy.1.resolve_left fun hl ↦ hy.2 (.inl hl)) (j + 1)).2 v
  suffices h₀ : toAbs _ _ (toOpen c.side c.fin (j + 1) x) = toAbs _ _ v by
    obtain ⟨z, rfl, hz⟩ := exists_glue c.fin_subset_lowFin c.lowFin_subset_side x v h₀
    exact ⟨z, (shrink_toOpen _ _ _ _).symm, hz⟩
  refine sub_eq_zero.1 (hD _ (hP _ fun K hK a ↦ ?_))
  have hT : MapsTo c.T c.lowFin (K : Set X)ᶜ := fun y hy ↦
    c.upFin_subset_compl hK (c.mapsTo_lowFin hy)
  have hf : c.fin ⊆ (K : Set X)ᶜ := c.fin_subset_upFin.trans (c.upFin_subset_compl hK)
  have hKo : IsOpen (K : Set X)ᶜ := K.isCompact.isClosed.isOpen_compl
  have hKs : (K : Set X)ᶜᶜ ⊆ c.side :=
    ((compl_compl _).subset.trans hK).trans c.core_subset_side
  rw [c.localValue_core h μ K hK, map_sub, map_sub, sub_eq_zero]
  have h₁ := H (pairPull c.T hT _ a)
  -- the value of the product with `x`
  have h₂ : localValue μ hf hKo c.isOpen_side hKs (cupPull _ (ContinuousMap.id _) h
      (toOpen c.side _ _ a) (toAbs _ _ (toOpen c.side c.fin (j + 1) x))) =
      c.totalForm h μ x (res c.fin_subset_lowFin _ (pairPull c.T hT _ a)) := by
    rw [show toAbs _ _ (toOpen c.side c.fin (j + 1) x) = absPull (inclMap c.side) (j + 1)
      (toAbs _ _ x) from toAbs_pairPull _ _ _ x, ← toOpen_cupPull, localValue_toOpen, res_cupPull,
      totalForm_apply, pairPull_res, c.pairPull_T_T _ _ hf]
    rfl
  -- the value of the product with `v`
  have h₃ : localValue μ hf hKo c.isOpen_side hKs (cupPull _ (ContinuousMap.id _) h
      (toOpen c.side _ _ a) (toAbs _ _ v)) =
      c.partForm h μ (shrink c.part_subset_side _ _ v)
        (toOpen c.part _ _ (pairPull c.T hT _ a)) := by
    have hKt : IsOpen (trace c.side (K : Set X)ᶜ) := hKo.preimage continuous_subtype_val
    have hu : trace c.side (c.lowFin ∪ (K : Set X)ᶜ) ⊆
        trace c.side c.lowFin ∪ trace c.side (K : Set X)ᶜ := subset_rfl
    obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = relCup (c.isOpen_trace_lowFin c.side) hKt hu h v
      (toOpen c.side _ _ a) := ⟨_, rfl⟩
    have hb : c.both ⊆ c.lowFin ∪ (K : Set X)ᶜ :=
      union_subset_union_right _ (c.upFin_subset_compl hK)
    have h₄ : cupPull _ (ContinuousMap.id _) h (toOpen c.side _ _ a) (toAbs _ _ v) =
        res (trace_mono c.side subset_union_right) _ c₁ := by
      rw [hc₁, res_relCup_self, relCup_eq_cupPull _ _ _ subset_rfl, res_self]
    have h₅ : pairPull c.partMap (mapsTo_partMap c.mapsTo_upFin) (j + 1)
        (toOpen c.part _ _ (pairPull c.T hT _ a)) = shrink c.part_subset_side _ _
          (res (trace_mono c.side (c.upFin_subset_compl hK)) _ (toOpen c.side _ _ a)) := by
      rw [c.pairPull_partMap_toOpen c.mapsTo_upFin, c.pairPull_T_T _ _ (c.upFin_subset_compl hK),
        ← toOpen_res, shrink_toOpen]
    have h₆ := pairPull_relCup (c.isOpen_trace_lowFin c.part) (c.isOpen_trace_upFin c.part)
      (c.trace_both_subset c.part) (c.isOpen_trace_lowFin c.side) (c.isOpen_trace_upFin c.side)
      (c.trace_both_subset c.side) h (inclOf c.part_subset_side) (mapsTo_inclOf _ _)
      (mapsTo_inclOf _ _) (mapsTo_inclOf _ _) v
      (res (trace_mono c.side (c.upFin_subset_compl hK)) _ (toOpen c.side _ _ a))
    have h₇ : relCup (c.isOpen_trace_lowFin c.side) (c.isOpen_trace_upFin c.side)
        (c.trace_both_subset c.side) h v
        (res (trace_mono c.side (c.upFin_subset_compl hK)) _ (toOpen c.side _ _ a)) =
          res (trace_mono c.side hb) _ c₁ := by
      rw [hc₁, res_relCup (c.isOpen_trace_lowFin c.side) (c.isOpen_trace_upFin c.side)
        (c.trace_both_subset c.side) _ _ _ h subset_rfl
        (trace_mono c.side (c.upFin_subset_compl hK)), res_self]
    rw [partForm_apply, h₅, h₄, localValue_res μ hf hKo c.isOpen_side hKs
      (c.isOpen_lowFin.union hKo) subset_union_right]
    refine Eq.trans ?_ (congrArg _ h₆)
    refine Eq.trans ?_ (localValue_shrink μ _ _ _ _ c.isOpen_side c.part_subset_side _).symm
    rw [h₇, localValue_res μ _ c.isOpen_both _ _ (c.isOpen_lowFin.union hKo) hb]
  exact h₂.trans (h₁.trans h₃.symm)

/-- **The index of an involution on cut data**: the form of the involution on `Hᵐ(X, fin; ℝ)` and
the form of the part have the same index. -/
theorem quadIndex_totalForm_eq [T2Space X] (c : Cut X) (h : (j + 1) + (j + 1) = n)
    (hm : Even (j + 1)) (μ : PairH ℝ X c.fin n →ₗ[ℝ] ℝ)
    (hμ : ∀ a, μ (pairPull c.T c.mapsTo_fin n a) = μ a) (hD : c.Detects ℝ (j + 1))
    (hP : ∀ κ : AbsH ℝ c.core (j + 1),
      (∀ (K : TopologicalSpace.Compacts X) (hK : (K : Set X) ⊆ c.core)
        (a : PairH ℝ X (K : Set X)ᶜ (j + 1)),
        localValue μ (c.fin_subset_upFin.trans (c.upFin_subset_compl hK))
          K.isCompact.isClosed.isOpen_compl c.isOpen_core ((compl_compl _).subset.trans hK)
          (cupPull _ (ContinuousMap.id _) h (toOpen c.core _ _ a) κ) = 0) → κ = 0)
    [FiniteDimensional ℝ (PairH ℝ X c.fin (j + 1))]
    [FiniteDimensional ℝ (PairH ℝ c.part (trace c.part c.lowFin) (j + 1))] :
    quadIndex (LinearMap.BilinMap.toQuadraticMap (c.totalForm h μ)) =
      quadIndex (LinearMap.BilinMap.toQuadraticMap (c.partForm h μ)) := by
  let V := PairH ℝ X c.fin (j + 1)
  let W := PairH ℝ c.part (trace c.part c.lowFin) (j + 1)
  let β : (V × W) →ₗ[ℝ] (V × W) →ₗ[ℝ] ℝ :=
    (c.totalForm h μ).compl₁₂ (LinearMap.fst ℝ V W) (LinearMap.fst ℝ V W) -
      (c.partForm h μ).compl₁₂ (LinearMap.snd ℝ V W) (LinearMap.snd ℝ V W)
  have hβ (a b : V × W) : β a b = c.totalForm h μ a.1 b.1 - c.partForm h μ a.2 b.2 := rfl
  let f : PairH ℝ X c.lowFin (j + 1) →ₗ[ℝ] V × W :=
    (res c.fin_subset_lowFin _).prod (toOpen c.part _ _)
  have h₀ : quadIndex (LinearMap.BilinMap.toQuadraticMap β) = 0 := by
    refine quadIndex_eq_zero_of_isotropic_sup_radical β (fun a b ↦ ?_) (LinearMap.range f) ?_ ?_
    · rw [hβ, hβ, c.totalForm_comm h μ hμ hm, c.partForm_comm h μ hμ hm]
    · rintro _ ⟨z, rfl⟩
      exact (hβ _ _).trans (sub_eq_zero.2 (c.partForm_toOpen h μ z z).symm)
    · intro a ha
      obtain ⟨z, hz, hz'⟩ := c.exists_of_orthogonal h μ hD hP a.1 a.2 fun z ↦
        sub_eq_zero.1 ((hβ a (f z)).symm.trans (ha _ ⟨z, rfl⟩))
      refine ⟨f z, ⟨z, rfl⟩, fun b ↦ ?_⟩
      have h₁ : (a - f z).2 = 0 := sub_eq_zero.2 hz.symm
      have h₂ : toAbs c.fin (j + 1) (a - f z).1 = 0 :=
        (map_sub (toAbs c.fin (j + 1)) a.1 (f z).1).trans (sub_eq_zero.2 hz'.symm)
      rw [hβ, h₁, map_zero, LinearMap.zero_apply, sub_zero, totalForm_apply]
      change μ (cupPull _ _ _ _ (toAbs c.fin (j + 1) (a - f z).1)) = 0
      rw [h₂, map_zero, map_zero]
  have h₁ : LinearMap.BilinMap.toQuadraticMap β =
      (LinearMap.BilinMap.toQuadraticMap (c.totalForm h μ)).prod
        (-LinearMap.BilinMap.toQuadraticMap (c.partForm h μ)) := by
    ext a
    exact sub_eq_add_neg _ _
  rw [h₁, quadIndex_prod, quadIndex_neg] at h₀
  omega

end Cut

end TopComb.InvolutionSignature
