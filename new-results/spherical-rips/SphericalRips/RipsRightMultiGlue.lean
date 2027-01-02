import SphericalRips.RipsRightGlue

/-!
# Gluing equivariant pair data over a finite partition

Manuscript, proof of Proposition `prop:right` at a critical bound where the tuples failing the
condition come in finitely many congruence classes. The labeled tuples with full positive span
at a closed bound split into finitely many open and closed pieces, each described by an
admissible condition (`PieceCover`). Equivariant homotopy-equivalence data of the pairs
`(E_N, A_N)` for every piece glue to data for the condition satisfied by every set:

* `pieceCase`: gluing a family of maps indexed by the pieces;
* `PairData.pieceUnion`: gluing pair data (the finite analogue of `PairData.union`).
-/

noncomputable section

open Finset Topology unitInterval

namespace SphericalRips.Law

variable {m N : ℕ} {α α' : ℝ} {ι : Type*}

/-- A finite partition of the labeled tuples with full positive span at the closed bound `-α`
into the open and closed pieces described by the admissible conditions `P j`. -/
structure PieceCover (m N : ℕ) (α : ℝ) (P : ι → Finset (Eu m) → Prop) : Prop where
  cover : ∀ x ∈ bandTup m (Fin N) α, FullPosSpan x → ∃ j, P j (univ.image x)
  disj : ∀ x ∈ bandTup m (Fin N) α, FullPosSpan x → ∀ j j', P j (univ.image x) →
    P j' (univ.image x) → j = j'
  adm : ∀ j, CAdm m N α (P j)

variable {P : ι → Finset (Eu m) → Prop}

namespace PieceCover

variable (hα : BandParam m α) (hP : PieceCover m N α P)
include hα hP

theorem cover' (z : BalLab m N α fun _ => True) : ∃ j, P j (univ.image z.1.1) :=
  hP.cover _ z.2.1 ((fullPosSpan_iff_exists_isBal (hα.noSmall z.2.1 univ)).mpr ⟨_, z.2.2.2⟩)

theorem disj' (z : BalLab m N α fun _ => True) {j j' : ι} (h : P j (univ.image z.1.1))
    (h' : P j' (univ.image z.1.1)) : j = j' :=
  hP.disj _ z.2.1 ((fullPosSpan_iff_exists_isBal (hα.noSmall z.2.1 univ)).mpr ⟨_, z.2.2.2⟩)
    j j' h h'

/-- The piece containing a point of `E_N`. -/
def idx (z : BalLab m N α fun _ => True) : ι := Classical.choose (hP.cover' hα z)

theorem idx_spec (z : BalLab m N α fun _ => True) : P (hP.idx hα z) (univ.image z.1.1) :=
  Classical.choose_spec (hP.cover' hα z)

theorem idx_eq (z : BalLab m N α fun _ => True) {j : ι} (h : P j (univ.image z.1.1)) :
    hP.idx hα z = j :=
  hP.disj' hα z (hP.idx_spec hα z) h

end PieceCover

/-! ## Gluing maps over the pieces -/

section Case

variable {α'' : ℝ} {T : Type*} [TopologicalSpace T] (hα : BandParam m α)
  (hP : PieceCover m N α P)

/-- Gluing a family of maps indexed by the pieces of a finite partition. -/
def pieceCase (F : ∀ j, C(T × BalLab m N α (P j), BalLab m N α'' (P j))) :
    C(T × BalLab m N α (fun _ => True), BalLab m N α'' fun _ => True) where
  toFun q := ofCond (P (hP.idx hα q.2))
    (F (hP.idx hα q.2) (q.1, toCond (P (hP.idx hα q.2)) q.2 (hP.idx_spec hα q.2)))
  continuous_toFun := by
    refine continuous_of_cover_nhds (s := fun j =>
      {q : T × BalLab m N α (fun _ => True) | P j (univ.image q.2.1.1)}) (fun q => ?_)
      fun j => ?_
    · exact ⟨hP.idx hα q.2, (((isClopen_cond _ hα (hP.adm _)).preimage
        continuous_snd).isOpen).mem_nhds (hP.idx_spec hα q.2)⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have e : ∀ q : {q : T × BalLab m N α (fun _ => True) | P j (univ.image q.2.1.1)},
          ofCond (P (hP.idx hα q.1.2)) (F (hP.idx hα q.1.2) (q.1.1,
            toCond (P (hP.idx hα q.1.2)) q.1.2 (hP.idx_spec hα q.1.2))) =
          ofCond (P j) (F j (q.1.1, toCond (P j) q.1.2 q.2)) := by
        intro q
        have key : ∀ j₁ j₂ (e : j₁ = j₂) (h₁ : P j₁ (univ.image q.1.2.1.1))
            (h₂ : P j₂ (univ.image q.1.2.1.1)),
            ofCond (P j₁) (F j₁ (q.1.1, toCond (P j₁) q.1.2 h₁)) =
              ofCond (P j₂) (F j₂ (q.1.1, toCond (P j₂) q.1.2 h₂)) := by
          intro j₁ j₂ e _ _; subst e; rfl
        exact key _ _ (hP.idx_eq hα q.1.2 q.2) _ _
      refine Continuous.congr ?_ fun q => (e q).symm
      exact (ofCond (P j)).continuous.comp ((F j).continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_toCond (P j)).comp ((continuous_snd.comp continuous_subtype_val).subtype_mk
            (p := fun z : BalLab m N α (fun _ => True) => P j (univ.image z.1.1))
            fun x => x.2))))

theorem pieceCase_eq (F : ∀ j, C(T × BalLab m N α (P j), BalLab m N α'' (P j))) (t : T)
    (z : BalLab m N α fun _ => True) {j : ι} (hz : P j (univ.image z.1.1)) :
    pieceCase hα hP F (t, z) = ofCond (P j) (F j (t, toCond (P j) z hz)) := by
  have key : ∀ j₁ j₂ (e : j₁ = j₂) (h₁ : P j₁ (univ.image z.1.1))
      (h₂ : P j₂ (univ.image z.1.1)),
      ofCond (P j₁) (F j₁ (t, toCond (P j₁) z h₁)) =
        ofCond (P j₂) (F j₂ (t, toCond (P j₂) z h₂)) := by
    intro j₁ j₂ e _ _; subst e; rfl
  exact key _ _ (hP.idx_eq hα z hz) _ _

theorem pieceCase_good {F : ∀ j, C(T × BalLab m N α (P j), BalLab m N α'' (P j))}
    (hF : ∀ j (ρ : Equiv.Perm (Fin N)) t z, F j (t, ρ • z) = ρ • F j (t, z))
    (hZ : ∀ j t z, z ∈ zeroStr m N α (P j) → F j (t, z) ∈ zeroStr m N α'' (P j)) :
    (∀ (ρ : Equiv.Perm (Fin N)) t z,
      pieceCase hα hP F (t, ρ • z) = ρ • pieceCase hα hP F (t, z)) ∧
    ∀ t z, z ∈ zeroStr m N α (fun _ => True) →
      pieceCase hα hP F (t, z) ∈ zeroStr m N α'' fun _ => True := by
  refine ⟨fun ρ t z => ?_, fun t z hz => ?_⟩
  · obtain ⟨j, hj⟩ := hP.cover' hα z
    have hj' := (cond_smul_iff (P j) z ρ).mpr hj
    rw [pieceCase_eq hα hP F t _ hj', pieceCase_eq hα hP F t _ hj,
      toCond_smul (P j) z ρ hj hj', hF, ofCond_smul]
  · obtain ⟨j, hj⟩ := hP.cover' hα z
    rw [pieceCase_eq hα hP F t _ hj]
    exact hZ j t _ hz

end Case

/-! ## Gluing pair data -/

namespace PairData

variable {h : α ≤ α'}

/-- **Gluing pair data** over a finite partition into admissible pieces. -/
def pieceUnion (hα : BandParam m α) (hα' : BandParam m α') (hP : PieceCover m N α P)
    (hP' : PieceCover m N α' P) (D : ∀ j, PairData m N α α' (P j) h) :
    PairData m N α α' (fun _ => True) h where
  i := balLabMono h
  r := atUnit (pieceCase hα' hP' fun j => constFam (D j).r)
  HX := pieceCase hα hP fun j => (D j).HX
  HY := pieceCase hα' hP' fun j => (D j).HY
  HX0 z := by
    obtain ⟨j, hj⟩ := hP.cover' hα z
    rw [pieceCase_eq hα hP _ _ _ hj, (D j).HX0]; rfl
  HX1 z := by
    obtain ⟨j, hj⟩ := hP.cover' hα z
    change _ = pieceCase hα' hP' (fun j => constFam (D j).r) ((), balLabMono h z)
    rw [pieceCase_eq hα hP _ _ _ hj, (D j).HX1, pieceCase_eq hα' hP' _ _ _ hj,
      (D j).i_apply]; rfl
  HY0 z := by
    obtain ⟨j, hj⟩ := hP'.cover' hα' z
    rw [pieceCase_eq hα' hP' _ _ _ hj, (D j).HY0]; rfl
  HY1 z := by
    obtain ⟨j, hj⟩ := hP'.cover' hα' z
    change _ = balLabMono h (pieceCase hα' hP' (fun j => constFam (D j).r) ((), z))
    rw [pieceCase_eq hα' hP' _ _ _ hj, (D j).HY1, pieceCase_eq hα' hP' _ _ _ hj,
      (D j).i_apply]; rfl
  i_eq := rfl
  r_good := by
    have := pieceCase_good hα' hP' (F := fun j => constFam (D j).r)
      (fun j ρ _ z => (D j).r_good.1 ρ z) (fun j _ z hz => (D j).r_good.2 z hz)
    exact ⟨fun ρ z => this.1 ρ () z, fun z hz => this.2 () z hz⟩
  HX_good := pieceCase_good hα hP (fun j => (D j).HX_good.1) fun j => (D j).HX_good.2
  HY_good := pieceCase_good hα' hP' (fun j => (D j).HY_good.1) fun j => (D j).HY_good.2

end PairData

end SphericalRips.Law
