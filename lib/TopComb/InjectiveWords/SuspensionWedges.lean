module

public import TopComb.InjectiveWords.Wedges
public import TopComb.Nerve.ContractibleUnions
public import TopComb.Nerve.Wedge
public import TopComb.PosetFibers.WedgeSuspension
public import TopComb.Index.Conn
import TopComb.ConnectedMaps.Gluing

/-!
# Suspensions, wedges and connectivity

* `TopComb.Nerve.isConnBelow_suspension`, `TopComb.Nerve.connGE_iterSuspension`: the connectivity
  of the iterated suspensions of a simplicial complex. No finiteness of the complex is assumed, and
  the suspension of the void complex is a complex with two vertices.
* `TopComb.Nerve.pathConnectedSpace_iterSuspension`: the `r`-fold suspension of every simplicial
  complex is path-connected for `r ≥ 2`.
* `TopComb.Nerve.nonempty_homotopyEquiv_points_join`: the join of `D + 1` points with a complex `M`
  is homotopy equivalent to the wedge of `D` spaces of the homotopy type of the suspension of `M`.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopologicalSpace TopComb.LatticeComplements
open scoped ContinuousMap

namespace TopComb.Nerve

/-! ### Connectivity of suspensions -/

section Connectivity

variable {α : Type*}

theorem singleton_mem_suspension (L : PreAbstractSimplicialComplex α) (b : Bool) :
    ({Sum.inr b} : Finset (α ⊕ Bool)) ∈ suspension L := by
  refine PreAbstractSimplicialComplex.mem_join_iff.2 ⟨Finset.singleton_nonempty _, Or.inl ?_,
    Or.inr (mem_sphereZero.2 ?_)⟩
  · ext
    simp
  · cases b
    · exact Or.inl (by ext; simp)
    · exact Or.inr (by ext; simp)

/-- The suspension of an `(m - 1)`-connected complex is `m`-connected. -/
theorem isConnBelow_suspension {L : PreAbstractSimplicialComplex α} {m : ℕ}
    (hL : IsConnBelow m (Poly L)) : IsConnBelow (m + 1) (Poly (suspension L)) := by
  classical
  have hcone (b : Bool) : IsConnBelow (m + 1) (Poly (L.join (simplex {b}))) := by
    have : ContractibleSpace (Poly (L.join (simplex ({b} : Finset Bool)))) := by
      refine contractibleSpace_poly_top_of_isCone (v := .inr b) ⟨?_, fun ρ hρ => ?_⟩
      · refine PreAbstractSimplicialComplex.mem_join_iff.2 ⟨Finset.singleton_nonempty _,
          Or.inl (by ext; simp),
          Or.inr (mem_simplex.2 ⟨⟨b, by simp⟩, fun x hx => by simpa using hx⟩)⟩
      · obtain ⟨-, h₁, h₂⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hρ
        refine PreAbstractSimplicialComplex.mem_join_iff.2 ⟨Finset.insert_nonempty _ _, ?_,
          Or.inr (mem_simplex.2 ⟨⟨b, by simp⟩, fun x hx => ?_⟩)⟩
        · rwa [show (insert (.inr b) ρ).toLeft = ρ.toLeft by ext; simp]
        · rcases Finset.mem_insert.1 (Finset.mem_toRight.1 hx) with h | h
          · exact Finset.mem_singleton.2 (Sum.inr_injective h)
          · rcases h₂ with h₂ | h₂
            · exact (Finset.notMem_empty x (h₂ ▸ Finset.mem_toRight.2 h)).elim
            · exact (mem_simplex.1 h₂).2 (Finset.mem_toRight.2 h)
    exact IsConnBelow.of_contractibleSpace _
  rw [suspension, sphereZero_eq, join_sup_right]
  refine ConnectedMaps.isConnBelow_poly_sup ⊤ (hcone false) (hcone true) ?_
  have h : simplex ({false} : Finset Bool) ⊓ simplex {true} = ⊥ := by
    refine SetLike.ext fun s => iff_of_false ?_ fun h => h
    rintro ⟨h₁, h₂⟩
    obtain ⟨⟨x, hx⟩, h₁⟩ := mem_simplex.1 h₁
    have h₃ := h₁ hx
    have h₄ := (mem_simplex.1 h₂).2 hx
    rw [Finset.mem_singleton] at h₃ h₄
    exact Bool.false_ne_true (h₃.symm.trans h₄)
  rw [← join_inf_right, h]
  exact (IsConnBelow.homeomorph_iff (joinBotHomeomorph L) m).1 hL

theorem connGE_suspension {L : PreAbstractSimplicialComplex α} {k : ℤ} (hL : ConnGE (Poly L) k) :
    ConnGE (Poly (suspension L)) (k + 1) := by
  intro m hm
  cases m with
  | zero => exact (isConnBelow_zero _).2 ⟨polyVertex (singleton_mem_suspension L true)⟩
  | succ m => exact isConnBelow_suspension (hL m (by push_cast at hm; omega))

/-- **The connectivity of iterated suspensions**: if `L` is `k`-connected, then `Σ^r L` is
`(k + r)`-connected. -/
theorem connGE_iterSuspension {L : PreAbstractSimplicialComplex α} {k : ℤ}
    (hL : ConnGE (Poly L) k) (r : ℕ) : ConnGE (Poly (iterSuspension L r)) (k + r) := by
  induction r with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact hL
  | succ r ih =>
    have := connGE_suspension ih
    rwa [add_assoc, ← Nat.cast_succ] at this

/-- The `r`-fold suspension of every complex is path-connected for `r ≥ 2`. -/
theorem pathConnectedSpace_iterSuspension (L : PreAbstractSimplicialComplex α) {r : ℕ}
    (hr : 2 ≤ r) : PathConnectedSpace (Poly (iterSuspension L r)) :=
  (connGE_iterSuspension (connGE_of_le_neg_two (X := Poly L) le_rfl) r).pathConnectedSpace
    (by omega)

end Connectivity

/-! ### The join with a finite set of points -/

/-- The image of a finite complex is finite. -/
theorem finite_faces_map {α β : Type*} [DecidableEq β] {M : PreAbstractSimplicialComplex α}
    (hM : M.faces.Finite) (f : α ↪ β) : (M.map f).faces.Finite :=
  (hM.image fun t => t.image f).subset fun _ hs =>
    (mem_map_iff.1 hs).imp fun _ ht => ⟨ht.1, ht.2⟩

/-- Finitely many finite complexes attached to a finite complex form a finite complex. -/
theorem finite_faces_attachComplex {ι κ J : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq J]
    [Finite J] {Y : PreAbstractSimplicialComplex ι} {K : J → PreAbstractSimplicialComplex κ}
    (hY : Y.faces.Finite) (hK : ∀ j, (K j).faces.Finite) (y : J → ι) (k : J → κ) :
    (attachComplex Y K y k).faces.Finite :=
  ((finite_faces_map hY _).union (Set.finite_iUnion fun j =>
    finite_faces_map (hK j) (attachVertex y k j))).subset fun _ hs =>
      hs.imp id fun ⟨j, hj⟩ => Set.mem_iUnion.2 ⟨j, hj⟩

section Points

variable {μ : Type}

/-- **The join of `D + 1` points with a complex `M`** is homotopy equivalent to a wedge of `D`
spaces that are homotopy equivalent to the suspension of `M`. The spaces are path-connected and
their base points have the homotopy extension property. -/
theorem nonempty_homotopyEquiv_points_join {D : ℕ} {M : PreAbstractSimplicialComplex μ}
    (hM : M.faces.Finite) {Y : Fin D → Type} [∀ j, TopologicalSpace (Y j)]
    (hY : ∀ j, PathConnectedSpace (Y j)) (y : ∀ j, Y j)
    (hy : ∀ j, HasHomotopyExtensionProperty ({y j} : Set (Y j)))
    (e : ∀ j, Poly (suspension M) ≃ₕ Y j) :
    Nonempty (Poly ((points (D + 1)).join M) ≃ₕ Wedge Y y) := by
  classical
  set N := (points (D + 1)).join M with hN
  let F : Set (Fin (D + 1) ⊕ μ) := Set.range fun j : Fin D => Sum.inl j.succ
  let ε : Fin D ≃ F := Equiv.ofInjective _ (Sum.inl_injective.comp (Fin.succ_injective D))
  have hmem {s : Finset (Fin (D + 1) ⊕ μ)} : s ∈ N ↔ s.Nonempty ∧
      (s.toLeft = ∅ ∨ s.toLeft ∈ points (D + 1)) ∧ (s.toRight = ∅ ∨ s.toRight ∈ M) :=
    PreAbstractSimplicialComplex.mem_join_iff
  have hone {s : Finset (Fin (D + 1) ⊕ μ)} (hs : s ∈ N) {i j : Fin (D + 1)} (hi : .inl i ∈ s)
      (hj : .inl j ∈ s) : i = j := by
    rcases (hmem.1 hs).2.1 with h | h
    · exact (Finset.notMem_empty i (h ▸ Finset.mem_toLeft.2 hi)).elim
    · obtain ⟨a, ha⟩ := mem_points.1 h
      have h₁ := Finset.mem_toLeft.2 hi
      have h₂ := Finset.mem_toLeft.2 hj
      rw [ha, Finset.mem_singleton] at h₁ h₂
      exact h₁.trans h₂.symm
  have hvert (i : Fin (D + 1)) : ({.inl i} : Finset (Fin (D + 1) ⊕ μ)) ∈ N :=
    hmem.2 ⟨Finset.singleton_nonempty _, Or.inr (mem_points.2 ⟨i, by ext; simp⟩),
      Or.inl (by ext; simp)⟩
  have : ContractibleSpace (Poly (fullSub N Fᶜ)) := by
    refine contractibleSpace_poly_top_of_isCone (v := .inl 0) ⟨⟨hvert 0, ?_⟩, fun ρ hρ => ?_⟩
    · rintro x hx ⟨j, rfl⟩
      exact (Fin.succ_ne_zero j) (Sum.inl_injective (Finset.mem_singleton.1 hx))
    · have hzero : ∀ i, .inl i ∈ ρ → i = 0 := fun i hi => by
        by_contra h
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 h
        exact hρ.2 hi ⟨j, rfl⟩
      refine ⟨hmem.2 ⟨Finset.insert_nonempty _ _, Or.inr (mem_points.2 ⟨0, ?_⟩), ?_⟩, ?_⟩
      · ext i
        simp only [Finset.mem_toLeft, Finset.mem_insert, Sum.inl.injEq, Finset.mem_singleton]
        exact ⟨fun h => h.elim id (hzero i), Or.inl⟩
      · rw [show (insert (.inl 0) ρ).toRight = ρ.toRight by ext; simp]
        exact (hmem.1 hρ.1).2.2
      · rintro x hx ⟨j, rfl⟩
        rcases Finset.mem_insert.1 hx with h | h
        · exact (Fin.succ_ne_zero j) (Sum.inl_injective h)
        · exact (Fin.succ_ne_zero j) (hzero _ h)
  -- the link of a point is `M`
  have hLk (v : F) (s : Finset (Fin (D + 1) ⊕ μ)) :
      s ∈ M.map (Function.Embedding.inr : μ ↪ Fin (D + 1) ⊕ μ) ↔
        s.Nonempty ∧ v.1 ∉ s ∧ insert v.1 s ∈ N := by
    obtain ⟨-, j, rfl⟩ := v
    rw [mem_map_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(M.isRelLowerSet_faces ht).1.image _, by simp,
        hmem.2 ⟨Finset.insert_nonempty _ _, Or.inr (mem_points.2 ⟨j.succ, by ext; simp⟩),
          Or.inr ?_⟩⟩
      rwa [show (insert (.inl j.succ) (t.image Function.Embedding.inr) :
        Finset (Fin (D + 1) ⊕ μ)).toRight = t by ext; simp]
    · rintro ⟨hne, hv, hs⟩
      have hl : ∀ i, .inl i ∉ s := fun i hi => by
        have := hone hs (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hi)
        subst this
        exact hv hi
      have hr : (insert (.inl j.succ) s).toRight = s.toRight := by ext; simp
      have hs' : s.toRight.image (Function.Embedding.inr : μ ↪ Fin (D + 1) ⊕ μ) = s := by
        ext x
        rcases x with x | x
        · simpa using hl x
        · simp
      refine ⟨s.toRight, ?_, hs'⟩
      rcases (hmem.1 hs).2.2 with h | h
      · rw [← hs', ← hr, h] at hne
        simp at hne
      · rwa [hr] at h
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_onePointWedge_suspension.{0} (N := N) (F := F)
    (by
      rintro s hs - ha - hb ⟨i, rfl⟩ ⟨j, rfl⟩
      exact congrArg Sum.inl (hone hs ha hb))
    (by
      rintro - ⟨j, rfl⟩
      exact hvert _) hLk
  -- the wedge as the wedge of the polyhedra
  set S := suspension (M.map (Function.Embedding.inr : μ ↪ Fin (D + 1) ⊕ μ))
  let k : F → (Fin (D + 1) ⊕ μ) ⊕ Bool := fun _ => .inr true
  let pt : F → PUnit.{1} := fun _ => PUnit.unit
  let B (j : Fin D) := S.map (attachVertex pt k (ε j))
  have hB (j : Fin D) : ({.inl PUnit.unit} : Finset (PUnit.{1} ⊕ F × _)) ∈ B j :=
    mem_map_iff.2 ⟨{.inr true}, singleton_mem_suspension _ true, by
      rw [Finset.image_singleton]
      exact congrArg _ (attachVertex_self (y := pt) (k := k) (ε j))⟩
  have hMfin : (M.map (Function.Embedding.inr : μ ↪ Fin (D + 1) ⊕ μ)).faces.Finite :=
    finite_faces_map hM _
  have hWfin : (onePointWedge.{0} (fun _ : F => S) k).faces.Finite := by
    have : Finite F := Set.finite_range _
    exact finite_faces_attachComplex (Set.toFinite _)
      (fun _ => finite_join hMfin finite_sphereZero) _ _
  obtain ⟨e₂⟩ := nonempty_homeomorph_wedge_poly (N := onePointWedge.{0} (fun _ : F => S) k)
    hWfin (B := B) (singleton_mem_onePointWedge _ _)
    (fun j => map_attachVertex_le_attachComplex (K := fun _ : F => S) (ε j)) hB (by
      rintro s (hs | ⟨v, hs⟩)
      · obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
        refine Or.inl ?_
        rw [mem_point.1 ht]
        rfl
      · exact Or.inr ⟨ε.symm v, by simpa only [B, Equiv.apply_symm_apply] using hs⟩) (by
      intro i j hij s hi hj
      obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hi
      obtain ⟨t', ht', h⟩ := mem_map_iff.1 hj
      refine Finset.eq_singleton_iff_nonempty_unique_mem.2
        ⟨((S).isRelLowerSet_faces ht).1.image _, fun x hx => ?_⟩
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 hx
      obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (h.symm ▸ hx)
      rcases x with x | ⟨l, x⟩
      · rfl
      · exact (hij (ε.injective ((attachVertex_eq_inr_iff.1 hv).2.1.trans
          (attachVertex_eq_inr_iff.1 hw).2.1.symm))).elim)
  obtain ⟨a⟩ := nonempty_homotopyEquiv_suspension_of_homotopyEquiv
    (relabelHomeomorph M (Function.Embedding.inr : μ ↪ Fin (D + 1) ⊕ μ)).toHomotopyEquiv
  obtain ⟨e₃⟩ := Wedge.nonempty_homotopyEquiv (x := fun j => polyVertex (hB j)) (y := y)
    (fun j => hasHomotopyExtensionProperty_polyVertex (hB j)) hy
    (fun j => ((relabelHomeomorph S _).symm.toHomotopyEquiv.trans a.symm).trans (e j))
    fun j => (hY j).joined _ _
  exact ⟨(e₁.trans e₂.symm.toHomotopyEquiv).trans e₃⟩

end Points

end TopComb.Nerve
