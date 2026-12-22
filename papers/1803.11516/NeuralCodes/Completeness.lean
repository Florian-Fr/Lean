module

public import NeuralCodes.Circuit
public import NeuralCodes.GateCollapse
public import NeuralCodes.Residue
public import NeuralCodes.Timing

/-!
# Collapsing the complex of a satisfied formula

Each variable contributes two stages. At rank zero the assignment chooses the filling of
the square. After the final gate opens, rank five removes that filling along the base.
All other stages remove a disk. A stage retains the faces shared with subsequent stages.
In particular a disk is removed along an edge unused by any subsequent stage.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes.SAT

private inductive Stage (m n : ℕ)
  | choose (i : Fin m)
  | clear (i : Fin m)
  | openGate (g : Gate m n)
  deriving Fintype

namespace Routed

variable {m n : ℕ} (r : Routing m n) (φ : Formula m n) (x : Fin m → Bool)

private def order : Stage m n → ℕ
  | .choose _ => 0
  | .clear _ => 5
  | .openGate g => time φ x g

private def piece : Stage m n → PreAbstractSimplicialComplex (Vertex m n)
  | .choose i => bBall n i
  | .clear i => bSide n i (x i)
  | .openGate g => gDisk r φ g

private def rest : Stage m n → PreAbstractSimplicialComplex (Vertex m n)
  | .choose i => bSide n i (x i) ⊔ simplex (edge (.sig i (x i)))
  | .clear i => bTree n i ⊔ simplex (edge (.sig i (!x i)))
  | .openGate g => remnant φ g (cut φ x g)

private theorem step (s : Stage m n) : CollapsesTo (piece r φ x s) (rest φ x s) := by
  cases s with
  | choose i => exact bBall_collapse n i (x i)
  | clear i => exact bSide_collapse n i (x i)
  | openGate g => exact gDisk_collapse r φ g (cut_port φ x g)

private theorem start_eq : (⨆ s, piece r φ x s) ⊔ residue φ x = network r φ := by
  apply le_antisymm
  · refine sup_le (iSup_le ?_) ?_
    · rintro (i | i | g)
      · exact ball_le_network r φ i
      · exact (bSide_le_ball n i (x i)).trans (ball_le_network r φ i)
      · exact disk_le_network r φ g
    exact iSup_le fun w => iSup_le fun _ => simplex_le_iff.mpr fun _ => wire_mem_network r φ w
  refine le_sup_of_le_left (sup_le (iSup_le ?_) (iSup_le ?_))
  · exact fun i => le_iSup (piece r φ x) (.choose i)
  · exact fun g => le_iSup (piece r φ x) (.openGate g)

private theorem axis_tree (i : Fin m) :
    simplex (edge .axis) ≤ bTree n i := by
  rw [bTree_eq]
  exact le_sup_left.trans le_sup_left

private theorem axis_side (i : Fin m) (b : Bool) :
    simplex (edge .axis) ≤ bSide n i b :=
  simplex_le_iff.mpr fun _ => (bSide_edges i b .axis).mpr (Or.inl rfl)

private theorem small_wire {σ : Finset (Vertex m n)} {w : Wire m n} (hn : σ.Nonempty)
    (h : σ ⊆ edge w) : σ.card = 1 ∨ σ = edge w := by
  have := card_pos.mpr hn
  by_cases hc : σ.card = 1
  · exact Or.inl hc
  exact Or.inr (eq_of_subset_of_card_le h (by rw [edge_card]; omega))

private theorem choose_wire {i : Fin m} {w : Wire m n} {σ : Finset (Vertex m n)}
    (hs : σ ∈ bBall n i) (h : σ ⊆ edge w) : σ ∈ rest φ x (.choose i) := by
  rcases small_wire (((bBall n i).isRelLowerSet_faces hs).1) h with hc | rfl
  · exact bBall_singletons i (x i) hc hs
  have he := (bBall_edges i w).mp hs
  by_cases hw : w = .sig i (x i)
  · subst w
    exact Or.inr (mem_simplex.mpr ⟨card_pos.mp (by rw [edge_card]; decide), Subset.rfl⟩)
  apply Or.inl
  apply (bSide_edges i (x i) w).mpr
  rcases he with h | h | h | ⟨b, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  right; right; right
  cases b <;> cases h : x i <;> simp_all

private theorem clear_wire {i : Fin m} {w : Wire m n} {σ : Finset (Vertex m n)}
    (hs : σ ∈ bSide n i (x i)) (h : σ ⊆ edge w) (hne : w ≠ .base i) :
    σ ∈ rest φ x (.clear i) := by
  have hn := ((bSide n i (x i)).isRelLowerSet_faces hs).1
  rcases small_wire hn h with hc | rfl
  · exact bSide_singletons i (x i) hc hs
  simp only [rest, bTree_eq]
  rcases (bSide_edges i (x i) w).mp hs with rfl | ⟨b, rfl⟩ | he | rfl
  · exact Or.inl (Or.inl (Or.inl (mem_simplex.mpr ⟨hn, Subset.rfl⟩)))
  · cases b
    · exact Or.inl (Or.inr (mem_simplex.mpr ⟨hn, Subset.rfl⟩))
    · exact Or.inl (Or.inl (Or.inr (mem_simplex.mpr ⟨hn, Subset.rfl⟩)))
  · exact (hne he).elim
  exact Or.inr (mem_simplex.mpr ⟨hn, Subset.rfl⟩)

private theorem fixes_residue (s : Stage m n) :
    piece r φ x s ⊓ residue φ x ≤ rest φ x s := by
  intro σ hσ
  obtain ⟨hs, hr⟩ := mem_inf.mp hσ
  obtain ⟨w, hw, hsub⟩ := residue_public hr
  cases s with
  | choose i => exact choose_wire φ x hs hsub
  | clear i =>
    exact clear_wire φ x hs hsub (by rintro rfl; exact hw)
  | openGate g =>
    refine gDisk_fixed r (cut_port φ x g) hs (fun k h => edge_public w g k (hsub h)) ?_
    rintro rfl
    exact not_keep_cut φ x g ((residue_edges φ x _).mp hr)

private theorem gate_side {g : Gate m n} {i : Fin m} (h : time φ x g ≤ 5) :
    edge (cut φ x g) ∉ bSide n i (x i) := by
  intro he
  have hw := (bSide_edges i (x i) _).mp he
  cases g with
  | lit k b =>
    simp [cut] at hw
    obtain ⟨rfl, rfl⟩ := hw
    simp [time] at h
  | _ => simp [cut] at hw

variable {φ x}

private theorem overlap (hx : ∀ j, ∃ k, x (φ j k).1 = (φ j k).2) (s t : Stage m n)
    (hne : s ≠ t) (hle : order φ x s ≤ order φ x t) :
    piece r φ x s ⊓ piece r φ x t ≤ rest φ x s := by
  intro σ hσ
  obtain ⟨hs, ht⟩ := mem_inf.mp hσ
  cases s with
  | choose i =>
    cases t with
    | choose j =>
      have he : i ≠ j := by rintro rfl; exact hne rfl
      exact Or.inl (axis_side i (x i) (bBall_inter n he hσ))
    | clear j =>
      by_cases he : i = j
      · subst j
        exact Or.inl ht
      exact Or.inl (axis_side i (x i)
        (bBall_inter n he ⟨hs, bSide_le_ball n j (x j) ht⟩))
    | openGate g =>
      obtain ⟨_, -, hw⟩ := gDisk_public r ht (fun _ hk => bBall_public hk hs)
      exact choose_wire φ x hs hw
  | clear i =>
    cases t with
    | choose j => exact absurd hle (by simp [order])
    | clear j =>
      have he : i ≠ j := by rintro rfl; exact hne rfl
      exact Or.inl (axis_tree i (bBall_inter n he
        ⟨bSide_le_ball n i (x i) hs, bSide_le_ball n j (x j) ht⟩))
    | openGate g =>
      have hb := bSide_le_ball n i (x i) hs
      obtain ⟨w, hu, hw⟩ := gDisk_public r ht (fun _ hk => bBall_public hk hb)
      refine clear_wire φ x hs hw ?_
      rintro rfl
      change g = .finish at hu
      subst g
      exact absurd hle (by simp [order, time])
  | openGate g =>
    have hp := cut_port φ x g
    cases t with
    | choose j => exact absurd hle (not_le_of_gt (time_pos φ x g))
    | clear i =>
      have hb := bSide_le_ball n i (x i) ht
      exact gDisk_fixed r hp hs (fun _ hk => bBall_public hk hb)
        (fun he => gate_side φ x hle (he ▸ ht))
    | openGate g' =>
      have he : g ≠ g' := by rintro rfl; exact hne rfl
      refine gDisk_fixed r hp hs (fun _ hk => he (gDisk_private r ht hk)) ?_
      rintro rfl
      exact (not_lt_of_ge hle) (time_cut hx he ((gDisk_edges r φ g' _).mp ht))

private theorem covered (hx : ∀ j, ∃ k, x (φ j k).1 = (φ j k).2) (s : Stage m n) :
    rest φ x s ≤ residue φ x ⊔ ⨆ t, ⨆ _ : order φ x s < order φ x t, piece r φ x t := by
  let M := residue φ x ⊔ ⨆ t, ⨆ _ : order φ x s < order φ x t, piece r φ x t
  have later (t : Stage m n) (ht : order φ x s < order φ x t) : piece r φ x t ≤ M :=
    le_sup_of_le_right (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
  have kept (w : Wire m n) (hw : Keep φ x w) : simplex (edge w) ≤ M :=
    le_sup_of_le_left (simplex_le_iff.mpr fun _ => (residue_edges φ x w).mpr hw)
  have gate (g : Gate m n) (w : Wire m n) (hu : Uses φ g w)
      (hg : order φ x s < time φ x g) : simplex (edge w) ≤ M :=
    (simplex_le_iff.mpr fun _ => (gDisk_edges r φ g w).mpr hu).trans (later (.openGate g) hg)
  change rest φ x s ≤ M
  cases s with
  | choose i =>
    exact sup_le (later (.clear i) (by simp [order]))
      (gate (.lit i (x i)) _ rfl (time_pos φ x _))
  | clear i =>
    refine sup_le ?_ (gate (.lit i (!x i)) (.sig i (!x i)) rfl (by simp [order, time]))
    rw [bTree_eq]
    exact sup_le (sup_le (kept .axis trivial) (kept (.leg i true) trivial))
      (kept (.leg i false) trivial)
  | openGate g =>
    refine iSup_le fun w => iSup_le fun h => ?_
    rcases kept_or_later hx h.1 h.2 with hk | ⟨i, rfl, hi⟩ | ⟨g', hg', hu⟩
    · exact kept w hk
    · exact (simplex_le_iff.mpr fun _ => (bSide_edges i (x i) (.base i)).mpr
        (Or.inr (Or.inr (Or.inl rfl)))).trans (later (.clear i) hi)
    exact gate g' w hu hg'

/-- A satisfying assignment gives a collapse to the tree of uncut edges. -/
theorem network_to_residue (hx : ∀ j, ∃ k, x (φ j k).1 = (φ j k).2) :
    CollapsesTo (network r φ) (residue φ x) := by
  rw [← start_eq r φ x]
  exact schedule (order φ x) (step r φ x) (fixes_residue r φ x) (overlap r hx) (covered r hx)

/-- Completeness of the construction for the collapse problem of Lemma 5.17. -/
theorem network_complete (h : Satisfiable φ) : Collapsible (network r φ) := by
  obtain ⟨x, hx⟩ := h
  exact collapsible_iff.mpr ⟨_, (network_to_residue r hx).trans (residue_collapse φ x)⟩

end Routed

variable {m n : ℕ} {φ : Formula m n} {x : Fin m → Bool}

theorem network_to_residue (hx : ∀ j, ∃ k, x (φ j k).1 = (φ j k).2) :
    CollapsesTo (network φ) (residue φ x) :=
  Routed.network_to_residue route hx

theorem network_complete (h : Satisfiable φ) : Collapsible (network φ) :=
  Routed.network_complete route h

end NeuralCodes.SAT
