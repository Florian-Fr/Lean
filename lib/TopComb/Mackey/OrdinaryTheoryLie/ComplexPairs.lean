module

public import TopComb.AdditiveInvariant.GComplex.Objects
public import TopComb.GCW.Subcomplex
public import TopComb.Mackey.OrdinaryTheoryLie.CellPairs

/-!
# Homology of the skeleta of a relative `G`-complex

Let `(X, A)` be a relative `G`-complex, with `A = X_{<0} ⊆ X_{<1} ⊆ ⋯`, where `X_{<n}` contains the
cells of dimension less than `n`, and let `h` be an ordinary homology theory.

* `RelGCWComplex.IsFiniteOr a K`: `K` has finite dimension and, unless the condition `a` holds,
  finitely many cells. For `a = False` these are the finite relative complexes; for `a = True` the
  relative complexes of finite dimension, which are considered for additive theories only;
* `GTopPair.IsComplexPair a P`: the pair `P` has such a structure;
* `RelGCWComplex.skel`, `over`, `layer`: `X_{<n}` as a `G`-subspace, and the pairs `(X, X_{<n})` and
  `(X_{<n+1}, X_{<n})`;
* `GHomologyTheory.IsOrdinary.subsingleton_layer`: `h_q(X_{<n+1}, X_{<n}) = 0` for `q ≠ n`;
* `subsingleton_over`: `h_q(X, X_{<n}) = 0` for `q < n`;
* `injective_toOver`: `h_n(X, A) → h_n(X, X_{<n})` is injective;
* `mem_range_toOver`: its image is the kernel of `h_n(X, X_{<n}) → h_{n-1}(X_{<n}, X_{<n-1})`;
* `surjective_layerToOver`: `h_n(X_{<n+1}, X_{<n}) → h_n(X, X_{<n})` is surjective, and its kernel
  is the image of `h_{n+1}(X_{<n+2}, X_{<n+1})` (`mem_ker_layerToOver`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]

open GTopPair

/-! ### Complexes with finiteness conditions -/

namespace RelGCWComplex

/-- The relative `G`-complex `K` has finite dimension and, unless the condition `a` holds, finitely
many cells. -/
structure IsFiniteOr {X : Type u} [TopologicalSpace X] [MulAction G X] {C D : Set X} (a : Prop)
    (K : RelGCWComplex.{u, u} G C D) : Prop where
  exists_dim : ∃ N, K.skeletonLT N = C
  finite_cells : a ∨ Finite K.Cells

variable {X : Type u} [TopologicalSpace X] [MulAction G X] {C D : Set X} {a : Prop}
  {K : RelGCWComplex.{u, u} G C D}

/-- A relative complex with finitely many cells has finite dimension. -/
theorem isFiniteOr_of_finite (hK : Finite K.Cells) : K.IsFiniteOr a where
  exists_dim := by
    have := hK
    obtain ⟨N, hN⟩ := (@Set.finite_range ℕ K.Cells (fun p => p.dim) hK).bddAbove
    refine ⟨N + 1, Subset.antisymm (K.skeletonLT_subset _) fun x hx => ?_⟩
    rcases K.mem_iff.1 hx with h | ⟨n, j, hj⟩
    · exact K.base_subset_skeletonLT _ h
    · exact (K.mem_skeletonLT_of_mem_openCell hj).2 (Nat.lt_succ_of_le (hN ⟨⟨n, j⟩, rfl⟩))
  finite_cells := .inr hK

theorem IsFiniteOr.skeletonLT_eq (hK : K.IsFiniteOr a) : ∃ N, ∀ m ≥ N, K.skeletonLT m = C :=
  let ⟨N, hN⟩ := hK.exists_dim
  ⟨N, fun _ hm => Subset.antisymm (K.skeletonLT_subset _) (hN.ge.trans (K.skeletonLT_mono hm))⟩

theorem IsFiniteOr.finite_cell (hK : K.IsFiniteOr a) (n : ℕ) : a ∨ Finite (K.cell n) :=
  hK.finite_cells.imp_right fun (_ : Finite K.Cells) =>
    Finite.of_injective (fun j => (⟨n, j⟩ : K.Cells)) sigma_mk_injective

/-- A relative complex has finitely many cells if it is described by finitely many cells in each
dimension and has finite dimension. -/
theorem finite_cells_of {N : ℕ} (hN : K.skeletonLT N = C)
    (h : ∀ n, ∃ c : GCellAttachment.{u, u, u} G (K.skeletonLT n) (K.skeletonLT (n + 1)) n,
      Finite c.ι) : Finite K.Cells := by
  have h1 : ∀ n, Finite (K.cell n) := fun n => by
    obtain ⟨c, _⟩ := h n
    choose f hf using (K.exists_openCell_eq_iff c rfl rfl).1
    refine Finite.of_injective f fun i j hij => ?_
    have := (hf i).symm.trans (hij ▸ hf j)
    have h2 := Cells.openCell_injective (K := K) (a₁ := ⟨n, i⟩) (a₂ := ⟨n, j⟩) this
    exact sigma_mk_injective h2
  have h2 : ∀ n ≥ N, IsEmpty (K.cell n) := fun n hn => ⟨fun j => by
    obtain ⟨x, hx⟩ := (K.cells n).openCell_nonempty j
    exact disjoint_left.1 (K.disjoint_openCell_skeletonLT hn j) hx
      (hN.symm ▸ K.openCell_subset n j hx)⟩
  refine Finite.of_injective (β := Σ n : Fin N, K.cell n) (fun p => ⟨⟨p.1, ?_⟩, p.2⟩) ?_
  · by_contra hp
    exact (h2 p.1 (not_lt.1 hp)).false p.2
  · intro p q hpq
    exact congrArg (fun r : Σ n : Fin N, K.cell n => (⟨r.1, r.2⟩ : K.Cells)) hpq

end RelGCWComplex

/-- The pair `P = (X, A)` is a relative `G`-complex of finite dimension and, unless the condition
`a` holds, with finitely many cells. -/
def GTopPair.IsComplexPair (a : Prop) (P : GTopPair G) : Prop :=
  ∃ K : RelGCWComplex.{u, u} G (univ : Set P.carrier) (P.sub : Set P.carrier), K.IsFiniteOr a

/-- A pair with finitely many cells of one dimension `n`, or, if `a` holds, any number of them. -/
theorem GCellAttachment.isFiniteOr_toComplex {X : Type u} [TopologicalSpace X] [MulAction G X]
    {A : Set X} {n : ℕ} (c : GCellAttachment.{u, u, u} G A univ n) (hA : IsClosed A) {a : Prop}
    (h : a ∨ Finite c.ι) : (c.toComplex hA).IsFiniteOr a where
  exists_dim := ⟨n + 1, ite_eq_right (Nat.not_succ_le_self n)⟩
  finite_cells := h.imp_right fun _ => by
    refine RelGCWComplex.finite_cells_of (N := n + 1) (ite_eq_right (Nat.not_succ_le_self n))
      fun m => ?_
    change ∃ c' : GCellAttachment.{u, u, u} G (if m ≤ n then A else univ)
      (if m + 1 ≤ n then A else univ) m, Finite c'.ι
    rcases lt_trichotomy m n with h | rfl | h
    · rw [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)]
      exact ⟨empty.{u, u, u} G A c.smul_mem_base m, inferInstanceAs (Finite PEmpty)⟩
    · rw [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self m)]
      exact ⟨c, inferInstance⟩
    · rw [ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 (h.trans (Nat.lt_succ_self m)))]
      exact ⟨empty.{u, u, u} G univ (fun _ _ _ => trivial) m, inferInstanceAs (Finite PEmpty)⟩

/-! ### The pairs of skeleta -/

namespace RelGCWComplex

variable {P : GTopPair G}
  (K : RelGCWComplex.{u, u} G (univ : Set P.carrier) (P.sub : Set P.carrier))

/-- The subspace `X_{<n}` as a `G`-subspace. -/
def skel (n : ℕ) : SubMulAction G P.carrier :=
  ⟨K.skeletonLT n, fun g _ hx => K.smul_mem_skeletonLT g hx⟩

theorem skel_mono {m n : ℕ} (h : m ≤ n) : K.skel m ≤ K.skel n := K.skeletonLT_mono h

theorem sub_le_skel (n : ℕ) : P.sub ≤ K.skel n := K.base_subset_skeletonLT n

/-- The pair `(X, X_{<n})`. -/
abbrev over (n : ℕ) : GTopPair G := ⟨P.carrier, K.skel n⟩

/-- The pair `(X_{<n+1}, X_{<n})`. -/
abbrev layer (n : ℕ) : GTopPair G := within (K.skel (n + 1)) (K.skel n)

/-- The map `(X, A) → (X, X_{<n})`. -/
abbrev toOver (n : ℕ) : P ⟶ K.over n := changeSub (K.sub_le_skel n)

/-- The map `(X_{<n+1}, X_{<n}) → (X, X_{<n})`. -/
abbrev layerToOver (n : ℕ) : K.layer n ⟶ K.over n := withinToPair (K.skel (n + 1)) (K.skel n)

/-- The cells of the pair `(X_{<n+1}, X_{<n})`. -/
def layerCells (n : ℕ) :
    GCellAttachment.{u, u, u} G ((K.layer n).sub : Set (K.layer n).carrier) univ n :=
  let c := (K.cells n).toSubtype (K.skel (n + 1)) Subset.rfl (K.isClosed_skeletonLT (n + 1))
  { c with
    subset := subset_univ _
    smul_charMap_mem := fun _ _ _ => trivial
    exists_eq := fun y _ hy => c.exists_eq y y.2 hy
    isClosed_of := fun S _ h h' => c.isClosed_of S (fun y _ => y.2) h h' }

theorem isClosed_layer_sub (n : ℕ) : IsClosed ((K.layer n).sub : Set (K.layer n).carrier) :=
  (K.isClosed_skeletonLT n).preimage continuous_subtype_val

end RelGCWComplex

/-! ### Vanishing -/

namespace GHomologyTheory.IsOrdinary

variable [IsTopologicalGroup G] {a : Prop} {P : GTopPair G}
  {K : RelGCWComplex.{u, u} G (univ : Set P.carrier) (P.sub : Set P.carrier)}
  (hK : K.IsFiniteOr a) {h : GHomologyTheory.{v} G} (ha : a → h.IsAdditive)

omit [IsTopologicalGroup G] in
include ha in
theorem _root_.TopComb.GHomologyTheory.hasSum_of_or {J : Type u} (hJ : a ∨ Finite J) (q : ℤ)
    (X : J → Type u) [∀ j, TopologicalSpace (X j)] [∀ j, MulAction G (X j)]
    [∀ j, ContinuousSMul G (X j)] : h.HasSum q X :=
  hJ.elim (fun h1 => (ha h1).hasSum) fun _ => h.hasSum_of_finite q X

variable (hh : h.IsOrdinary)

include hK ha hh

/-- `h_q(X_{<n+1}, X_{<n}) = 0` for `q ≠ n`. -/
theorem subsingleton_layer {n : ℕ} {q : ℤ} (hq : q ≠ n) : Subsingleton ((h.h q).obj (K.layer n)) :=
  (K.layerCells n).subsingleton_of_ne hh (K.isClosed_layer_sub n)
    (fun q => h.hasSum_of_or ha (hK.finite_cell n) q fun j => G ⧸ K.isotropy n j) hq

theorem injective_step {n : ℕ} {q : ℤ} (hq : q ≠ n) :
    Injective (h.map q (changeSub (K.skel_mono n.le_succ) : K.over n ⟶ K.over (n + 1))) := by
  have := hh.subsingleton_layer hK ha hq
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := (h.exact_incl_proj (K.skel_mono n.le_succ) q x).1 hx
  rw [Subsingleton.elim y 0, map_zero]

theorem surjective_step {n : ℕ} {q : ℤ} (hq : q ≠ n) :
    Surjective (h.map (q + 1)
      (changeSub (K.skel_mono n.le_succ) : K.over n ⟶ K.over (n + 1))) := fun x => by
  have := hh.subsingleton_layer hK ha hq
  exact (h.exact_proj_tripleδ (K.skel_mono n.le_succ) q x).1 (Subsingleton.elim _ _)

/-- `h_q(X, X_{<n}) = 0` for `q < n`. -/
theorem subsingleton_over {n : ℕ} {q : ℤ} (hq : q < n) :
    Subsingleton ((h.h q).obj (K.over n)) := by
  obtain ⟨N, hN⟩ := hK.skeletonLT_eq
  have key : ∀ d n : ℕ, N ≤ n + d → q < n → Subsingleton ((h.h q).obj (K.over n)) := by
    intro d
    induction d with
    | zero =>
      intro n hn _
      exact h.subsingleton_of_sub_eq_top (K.over n) (fun x => (hN n hn).ge (mem_univ x)) q
    | succ d ih =>
      intro n hn hq
      have := ih (n + 1) (by omega) (by push_cast; omega)
      exact (hh.injective_step hK ha hq.ne).subsingleton
  exact key N n (Nat.le_add_left _ _) hq

/-- `h_n(X, A) → h_n(X, X_{<m})` is injective for `m ≤ n`. -/
theorem injective_toOver {m : ℕ} {q : ℤ} (hm : (m : ℤ) ≤ q) :
    Injective (h.map q (K.toOver m)) := by
  induction m with
  | zero =>
    refine (h.bijective_map_of_inverse q (K.toOver 0) ⟨EquivariantMap.id G _, fun x hx => ?_⟩
      (fun _ => rfl) fun _ => rfl).1
    exact K.skeletonLT_zero.subset hx
  | succ m ih =>
    have h1 := (hh.injective_step hK ha (n := m) (q := q) (by push_cast at hm; omega)).comp
      (ih (by push_cast at hm; omega))
    have h2 := fun x => h.map_map q (K.toOver m) (changeSub (K.skel_mono m.le_succ)) x
    exact (funext h2 : _ ∘ _ = _) ▸ h1

/-- `h_{q+1}(X, A) → h_{q+1}(X, X_{<m})` is surjective for `m ≤ q`. -/
theorem surjective_toOver {m : ℕ} {q : ℤ} (hm : (m : ℤ) ≤ q) :
    Surjective (h.map (q + 1) (K.toOver m)) := by
  induction m with
  | zero =>
    refine (h.bijective_map_of_inverse (q + 1) (K.toOver 0)
      ⟨EquivariantMap.id G _, fun x hx => ?_⟩ (fun _ => rfl) fun _ => rfl).2
    exact K.skeletonLT_zero.subset hx
  | succ m ih =>
    have h1 := (hh.surjective_step hK ha (n := m) (q := q) (by push_cast at hm; omega)).comp
      (ih (by push_cast at hm; omega))
    have h2 := fun x => h.map_map (q + 1) (K.toOver m) (changeSub (K.skel_mono m.le_succ)) x
    exact (funext h2 : _ ∘ _ = _) ▸ h1

/-- The image of `h_{n+1}(X, A) → h_{n+1}(X, X_{<n+1})` is the kernel of the connecting
homomorphism to `h_n(X_{<n+1}, X_{<n})`. -/
theorem mem_range_toOver {n : ℕ} {x : (h.h (n + 1)).obj (K.over (n + 1))}
    (hx : h.tripleδ (K.skel n) (K.skel (n + 1)) n x = 0) :
    ∃ y, h.map (n + 1) (K.toOver (n + 1)) y = x := by
  obtain ⟨z, rfl⟩ := (h.exact_proj_tripleδ (K.skel_mono n.le_succ) n x).1 hx
  obtain ⟨y, rfl⟩ := hh.surjective_toOver hK ha (m := n) le_rfl z
  exact ⟨y, (h.map_map _ (K.toOver n) (changeSub (K.skel_mono n.le_succ)) y).symm⟩

/-- `h_n(X_{<n+1}, X_{<n}) → h_n(X, X_{<n})` is surjective. -/
theorem surjective_layerToOver (n : ℕ) : Surjective (h.map n (K.layerToOver n)) := fun x => by
  have := hh.subsingleton_over hK ha (n := n + 1) (q := n) (by push_cast; omega)
  exact (h.exact_incl_proj (K.skel_mono n.le_succ) n x).1 (Subsingleton.elim _ _)

/-- The kernel of `h_n(X_{<n+1}, X_{<n}) → h_n(X, X_{<n})` is the image of
`h_{n+1}(X_{<n+2}, X_{<n+1})`. -/
theorem mem_ker_layerToOver {n : ℕ} {x : (h.h n).obj (K.layer n)}
    (hx : h.map n (K.layerToOver n) x = 0) :
    ∃ y : (h.h (n + 1)).obj (K.layer (n + 1)), h.tripleδ (K.skel n) (K.skel (n + 1)) n
      (h.map (n + 1) (K.layerToOver (n + 1)) y) = x := by
  obtain ⟨z, rfl⟩ := (h.exact_tripleδ_incl (K.skel_mono n.le_succ) n x).1 hx
  obtain ⟨y, rfl⟩ := hh.surjective_layerToOver hK ha (n + 1) z
  exact ⟨y, rfl⟩

/-- `h_q(X, A) = 0` for `q < 0`. -/
theorem subsingleton_of_neg {q : ℤ} (hq : q < 0) : Subsingleton ((h.h q).obj P) := by
  have := hh.subsingleton_over hK ha (n := 0) hq
  have h1 := h.bijective_map_of_inverse q (K.toOver 0)
    ⟨EquivariantMap.id G _, fun x hx => K.skeletonLT_zero.subset hx⟩ (fun _ => rfl) fun _ => rfl
  exact h1.1.subsingleton

end GHomologyTheory.IsOrdinary

end TopComb
