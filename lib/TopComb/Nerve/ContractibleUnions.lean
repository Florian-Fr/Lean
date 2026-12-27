module

public import TopComb.Connectivity.GlueComplex
public import TopComb.Nerve.JoinInvariance
public import TopComb.Nerve.NerveLemma
public import TopComb.Nerve.TwoCones

/-!
# Unions of complexes with contractible intersections

Let `X₁, …, X_d` be simplicial complexes such that all intersections `⋂ i ∈ I, X i` with
`∅ ≠ I ≠ {1, …, d}` are contractible.

* `TopComb.Nerve.nonempty_homotopyEquiv_iSup_iterSuspension`: the union `X₁ ∪ ⋯ ∪ X_d` is homotopy
  equivalent to the `(d - 1)`-fold suspension of the intersection `X₁ ∩ ⋯ ∩ X_d`.
* `TopComb.Nerve.contractibleSpace_iSup`: if the intersection of all complexes is contractible as
  well, then the union is contractible.

The iterated suspension is `TopComb.Nerve.iterSuspension P r`, the `r`-fold simplicial suspension of
`P`, where the suspension of the void complex is the complex with two vertices and no edge. No
finiteness of the complexes is assumed.

The proof is by induction on `d`, with the case of two complexes from `TopComb.Nerve.TwoCones`.

## References

* W. Chachólski, R. Levi, R. Meshulam, *On the topology of complexes of injective words*,
  arXiv:1908.03394, Lemma 2.3.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex ContinuousMap

universe u v

namespace TopComb.Nerve

/-! ### Iterated suspensions -/

/-- The vertices of the `r`-fold suspension of a complex with vertices in `α`. -/
def SuspVertex (α : Type u) : ℕ → Type u
  | 0 => α
  | r + 1 => SuspVertex α r ⊕ Bool

/-- The `r`-fold simplicial suspension `Σ^r P`. -/
def iterSuspension {α : Type u} (P : PreAbstractSimplicialComplex α) :
    ∀ r, PreAbstractSimplicialComplex (SuspVertex α r)
  | 0 => P
  | r + 1 => suspension (iterSuspension P r)

variable {α : Type u} {β : Type v}

@[simp] theorem iterSuspension_zero (P : PreAbstractSimplicialComplex α) :
    iterSuspension P 0 = P := rfl

theorem iterSuspension_succ (P : PreAbstractSimplicialComplex α) (r : ℕ) :
    iterSuspension P (r + 1) = suspension (iterSuspension P r) := rfl

/-- Iterated suspensions are homotopy invariant. -/
theorem nonempty_homotopyEquiv_iterSuspension {P : PreAbstractSimplicialComplex α}
    {Q : PreAbstractSimplicialComplex β} (e : Poly P ≃ₕ Poly Q) (r : ℕ) :
    Nonempty (Poly (iterSuspension P r) ≃ₕ Poly (iterSuspension Q r)) := by
  induction r with
  | zero => exact ⟨e⟩
  | succ r ih => exact ih.elim nonempty_homotopyEquiv_suspension_of_homotopyEquiv

/-- `Σ^s (Σ^r P) ≃ Σ^(r + s) P`. -/
theorem nonempty_homotopyEquiv_iterSuspension_add (P : PreAbstractSimplicialComplex α) (r s : ℕ) :
    Nonempty (Poly (iterSuspension (iterSuspension P r) s) ≃ₕ Poly (iterSuspension P (r + s))) := by
  induction s with
  | zero => exact ⟨.refl _⟩
  | succ s ih => exact ih.elim nonempty_homotopyEquiv_suspension_of_homotopyEquiv

theorem finite_iterSuspension {P : PreAbstractSimplicialComplex α} (hP : P.faces.Finite) (r : ℕ) :
    (iterSuspension P r).faces.Finite := by
  induction r with
  | zero => exact hP
  | succ r ih => exact finite_join ih finite_sphereZero

/-- The suspension of a contractible complex is contractible. -/
theorem contractibleSpace_suspension (P : PreAbstractSimplicialComplex α)
    [ContractibleSpace (Poly P)] : ContractibleSpace (Poly (suspension P)) := by
  classical
  exact contractibleSpace_poly_join P _ finite_sphereZero

theorem contractibleSpace_iterSuspension (P : PreAbstractSimplicialComplex α)
    [ContractibleSpace (Poly P)] (r : ℕ) : ContractibleSpace (Poly (iterSuspension P r)) := by
  induction r with
  | zero => assumption
  | succ r ih => exact contractibleSpace_suspension _

/-! ### Unions -/

theorem iSup_fin_succ {d : ℕ} (X : Fin (d + 1) → PreAbstractSimplicialComplex α) :
    ⨆ i, X i = (⨆ i : Fin d, X i.castSucc) ⊔ X (Fin.last d) := by
  refine SetLike.ext fun s => ?_
  rw [mem_sup_iff, mem_iSup_iff, mem_iSup_iff]
  exact Fin.exists_fin_succ'

theorem iSup_inf_right {κ : Type*} (X : κ → PreAbstractSimplicialComplex α)
    (Y : PreAbstractSimplicialComplex α) : (⨆ i, X i) ⊓ Y = ⨆ i, X i ⊓ Y := by
  refine SetLike.ext fun s => ?_
  change s ∈ ⨆ i, X i ∧ s ∈ Y ↔ _
  rw [mem_iSup_iff, mem_iSup_iff]
  exact ⟨fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩

/-- The intersections of the complexes `X i ∩ X d`, `i < d`. -/
private theorem iInf_inf_last {d : ℕ} (X : Fin (d + 1) → PreAbstractSimplicialComplex α)
    {I : Finset (Fin d)} (hI : I.Nonempty) : ⨅ i ∈ I, X i.castSucc ⊓ X (Fin.last d) =
      ⨅ i ∈ insert (Fin.last d) (I.map Fin.castSuccEmb), X i := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI
  refine SetLike.ext fun s => ?_
  rw [mem_iInf_finset, mem_iInf_finset]
  refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h i hi => ⟨?_, ?_⟩⟩
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · exact (h i₀ hi₀).2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
      exact (h j hj).1
  · exact h _ (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hi))
  · exact h _ (Finset.mem_insert_self _ _)

private theorem iInf_map_castSucc {d : ℕ} (X : Fin (d + 1) → PreAbstractSimplicialComplex α)
    (I : Finset (Fin d)) : ⨅ i ∈ I, X i.castSucc = ⨅ i ∈ I.map Fin.castSuccEmb, X i := by
  refine SetLike.ext fun s => ?_
  rw [mem_iInf_finset, mem_iInf_finset]
  simp

private theorem iInf_singleton_eq {κ : Type*} (X : κ → PreAbstractSimplicialComplex α) (i : κ) :
    ⨅ j ∈ ({i} : Finset κ), X j = X i := by simp

/-- **A union of complexes with contractible intersections.** If all intersections of at least one
of the complexes `X i` are contractible, then the union of the complexes is contractible. -/
theorem contractibleSpace_iSup {d : ℕ} (X : Fin (d + 1) → PreAbstractSimplicialComplex α)
    (h : ∀ I : Finset (Fin (d + 1)), I.Nonempty → ContractibleSpace (Poly (⨅ i ∈ I, X i))) :
    ContractibleSpace (Poly (⨆ i, X i)) := by
  classical
  induction d with
  | zero =>
    have := h {0} (Finset.singleton_nonempty 0)
    rw [iInf_singleton_eq] at this
    let _ : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    rwa [iSup_unique, show (default : Fin (0 + 1)) = 0 from rfl]
  | succ d ih =>
    rw [iSup_fin_succ]
    have h₁ := ih (fun i => X i.castSucc) fun I hI => by
      rw [iInf_map_castSucc]
      exact h _ (hI.map)
    have h₂ := ih (fun i => X i.castSucc ⊓ X (Fin.last _)) fun I hI => by
      rw [iInf_inf_last X hI]
      exact h _ (Finset.insert_nonempty _ _)
    rw [← iSup_inf_right] at h₂
    have h₃ := h {Fin.last _} (Finset.singleton_nonempty _)
    rw [iInf_singleton_eq] at h₃
    obtain ⟨e, -⟩ := exists_homotopyEquiv_inclusion_sup (⨆ i : Fin (d + 1), X i.castSucc)
      (X (Fin.last _))
    exact e.symm.contractibleSpace

/-- **Unions of complexes with contractible proper intersections.** If the intersections
`⋂ i ∈ I, X i` for `∅ ≠ I ≠ {0, …, d}` are contractible, then the union of the `d + 1` complexes
`X i` is homotopy equivalent to the `d`-fold suspension of their intersection. Lemma 2.3 of
arXiv:1908.03394. -/
theorem nonempty_homotopyEquiv_iSup_iterSuspension {d : ℕ}
    (X : Fin (d + 1) → PreAbstractSimplicialComplex α)
    (h : ∀ I : Finset (Fin (d + 1)), I.Nonempty → I ≠ Finset.univ →
      ContractibleSpace (Poly (⨅ i ∈ I, X i))) :
    Nonempty (Poly (⨆ i, X i) ≃ₕ Poly (iterSuspension (⨅ i, X i) d)) := by
  classical
  induction d with
  | zero =>
    let _ : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    rw [iSup_unique, iInf_unique]
    exact ⟨.refl _⟩
  | succ d ih =>
    have hlast (I : Finset (Fin (d + 1))) : I.map Fin.castSuccEmb ≠ Finset.univ := fun hI => by
      have := hI ▸ Finset.mem_univ (Fin.last (d + 1))
      obtain ⟨i, -, hi⟩ := Finset.mem_map.1 this
      exact (Fin.castSucc_lt_last i).ne hi
    have h₁ := contractibleSpace_iSup (fun i => X i.castSucc) fun I hI => by
      rw [iInf_map_castSucc]
      exact h _ hI.map (hlast I)
    have h₂ : ContractibleSpace (Poly (X (Fin.last _))) := by
      have := h {Fin.last _} (Finset.singleton_nonempty _) fun h => by
        have := h ▸ Finset.mem_univ (0 : Fin (d + 1 + 1))
        exact absurd (Finset.mem_singleton.1 this) (Fin.last_pos).ne
      rwa [iInf_singleton_eq] at this
    obtain ⟨e⟩ := ih (fun i => X i.castSucc ⊓ X (Fin.last _)) fun I hI hI' => by
      rw [iInf_inf_last X hI]
      refine h _ (Finset.insert_nonempty _ _)
        fun hu => hI' (Finset.eq_univ_iff_forall.2 fun i => ?_)
      have := hu ▸ Finset.mem_univ i.castSucc
      rcases Finset.mem_insert.1 this with hi | hi
      · exact ((Fin.castSucc_lt_last i).ne hi).elim
      · obtain ⟨j, hj, hij⟩ := Finset.mem_map.1 hi
        rwa [Fin.castSucc_injective _ hij] at hj
    have hinf : ⨅ i : Fin (d + 1), X i.castSucc ⊓ X (Fin.last _) = ⨅ i, X i := by
      refine le_antisymm (le_iInf fun i => ?_) (le_iInf fun i => le_inf (iInf_le _ _) (iInf_le _ _))
      induction i using Fin.lastCases with
      | last => exact (iInf_le _ 0).trans inf_le_right
      | cast i => exact (iInf_le _ i).trans inf_le_left
    rw [← iSup_inf_right, hinf] at e
    obtain ⟨e₁⟩ := nonempty_homotopyEquiv_suspension_inf (iSup_fin_succ X).symm
    obtain ⟨e₂⟩ := nonempty_homotopyEquiv_suspension_of_homotopyEquiv e
    exact ⟨e₁.trans e₂⟩

end TopComb.Nerve
