module

public import TopComb.Morse.Patchwork
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone

/-! # A matching on a star cluster

For Lemma 7 of arXiv:2103.01040. Sort the faces by the set of vertices
of the distinguished simplex that can be adjoined. On each nonempty
fibre toggle one such vertex, leaving just one unmatched vertex in
the cluster. Faces outside it stay unmatched.
-/

@[expose] public section
noncomputable section
namespace TopComb.CubeRips

open Finset TauCeti.SetLike PreAbstractSimplicialComplex PosetMatching
open scoped Classical

variable {V : Type} [DecidableEq V]

private abbrev Index (V : Type) := Prop × (Finset V)ᵒᵈ

/-- Vertices of the distinguished simplex which extend a given face. -/
def options (K : PreAbstractSimplicialComplex V) (R σ : Finset V) :=
  R.filter fun x => insert x σ ∈ K

variable {K : PreAbstractSimplicialComplex V} {R σ : Finset V} {x : V}

theorem mem_options : x ∈ options K R σ ↔ x ∈ R ∧ insert x σ ∈ K :=
  mem_filter

private theorem rev {τ : Finset V} (h : σ ⊆ τ) : options K R τ ⊆ options K R σ := by
  intro x hx
  obtain ⟨hR,hK⟩ := mem_options.mp hx
  exact mem_options.mpr ⟨hR,(K.isRelLowerSet_faces hK).2
    (insert_subset_insert x h) (insert_nonempty _ _)⟩

private def tag (K : PreAbstractSimplicialComplex V) (R : Finset V) :
    Finset V →o Index V where
  toFun σ := (σ.Nonempty,OrderDual.toDual (options K R σ))
  monotone' _ _ h := ⟨fun hn => hn.mono h,rev h⟩

/-- Any two allowed vertices can be adjoined together. -/
def Compatible (K : PreAbstractSimplicialComplex V) (R : Finset V) : Prop :=
  ∀ σ : Finset V, ∀ x ∈ options K R σ, ∀ y ∈ options K R σ, insert x (insert y σ) ∈ K

private theorem adding (h : Compatible K R) (hx : x ∈ options K R σ) :
    options K R (insert x σ) = options K R σ := by
  apply Subset.antisymm (rev (subset_insert _ _))
  intro y hy
  exact mem_options.mpr ⟨(mem_options.mp hy).1,h σ y hy x hx⟩

private theorem erasing (h : Compatible K R) (hx : x ∈ options K R σ) (hσ : x ∈ σ) :
    options K R (σ.erase x) = options K R σ := by
  have he := adding h (rev (erase_subset x σ) hx)
  rwa [insert_erase hσ,eq_comm] at he

private theorem root_tag (h : Compatible K R) (hr : ∀ x ∈ R, ({x} : Finset V) ∈ K)
    (hx : x ∈ R) : options K R {x} = R := by
  have h₀ : options K R ∅ = R := by
    ext y
    rw [mem_options]
    exact ⟨And.left,fun hy => ⟨hy,hr y hy⟩⟩
  exact (adding h (h₀.symm ▸ hx)).trans h₀

private def pick {R : Finset V} (h : R.Nonempty) : V := h.choose

private def piece (φ : Finset V →o Index V) (q : Index V) :
    PosetMatching (φ ⁻¹' {q} : Set (Finset V)) :=
  if h : q.1 ∧ (OrderDual.ofDual q.2).Nonempty then
    insertMatching (fun σ => σ ∈ (φ ⁻¹' {q} : Set (Finset V))) (pick h.2)
  else default

private theorem piece_acyclic (φ : Finset V →o Index V) (q : Index V) :
    (piece φ q).IsAcyclic := by
  unfold piece
  by_cases hq : q.1 ∧ (OrderDual.ofDual q.2).Nonempty
  · rw [dite_eq_left hq]
    exact isAcyclic_insertMatching
  rw [dite_eq_right hq]
  exact isAcyclic_of_strictMono_step (fun _ => (0:ℕ)) (fun _ _ h => h.1.elim)

/-- Apply the patchwork theorem on the set of all finite subsets. -/
theorem cluster (h : Compatible K R) (hr : ∀ x ∈ R, ({x} : Finset V) ∈ K)
    (hR : R.Nonempty) :
    ∃ M : PosetMatching (Finset V), M.IsAcyclic ∧ ∃ v ∈ R, ∀ σ : Finset V,
      σ ∈ M.critical ↔ (σ ∈ K → σ = {v} ∨ options K R σ = ∅) := by
  let φ := tag K R
  refine ⟨patch φ (piece φ),isAcyclic_patch (piece_acyclic φ),
    hR.choose,hR.choose_spec,fun σ => ?_⟩
  rw [mem_critical_patch (M := piece φ) (φ := φ) (rfl : φ σ = φ σ)]
  unfold piece
  by_cases hq : (φ σ).1 ∧ (OrderDual.ofDual (φ σ).2).Nonempty
  · rw [dite_eq_left hq]
    have hσ : σ.Nonempty := hq.1
    have hn : (options K R σ).Nonempty := hq.2
    let x := hn.choose
    have hx : x ∈ options K R σ := hn.choose_spec
    have hm : σ ∈ K := (K.isRelLowerSet_faces (mem_options.mp hx).2).2 (subset_insert _ _) hσ
    rw [mem_critical_insertMatching]
    change (x ∉ σ ∧ ¬ φ (insert x σ) = φ σ) ∨ (x ∈ σ ∧ ¬ φ (σ.erase x) = φ σ) ↔ _
    have he (he : σ = {hR.choose}) : x = hR.choose := by
      have hu : options K R σ = R := he.symm ▸ root_tag h hr hR.choose_spec
      exact (show hn.choose = hR.choose by congr)
    constructor
    · rintro (⟨_,hne⟩|⟨hmem,hne⟩) _
      · exact (hne (Prod.ext (propext (iff_of_true (insert_nonempty _ _) hσ))
          (congrArg OrderDual.toDual (adding h hx)))).elim
      left
      have he' : σ = {x} := by
        by_contra h'
        have hn' : (σ.erase x).Nonempty :=
          nonempty_iff_ne_empty.mpr (fun he =>
            h' (((erase_eq_empty_iff σ x).mp he).resolve_left hσ.ne_empty))
        exact hne (Prod.ext (propext (iff_of_true hn' hσ))
          (congrArg OrderDual.toDual (erasing h hx hmem)))
      have hu : options K R σ = R :=
        he'.symm ▸ root_tag h hr (mem_options.mp hx).1
      exact he'.trans (congrArg singleton (show x = hR.choose by unfold x; congr))
    · intro hc
      have hs := (hc hm).resolve_right hn.ne_empty
      right
      refine ⟨by rw [he hs,hs]; simp,fun hh => ?_⟩
      have hl : (σ.erase x).Nonempty := (congrArg Prod.fst hh).mpr hσ
      rw [he hs,hs,erase_singleton] at hl
      exact not_nonempty_empty hl
  · rw [dite_eq_right hq]
    have hem : (⟨σ,rfl⟩ : (φ ⁻¹' {φ σ} : Set (Finset V))) ∈
        (default : PosetMatching _).critical :=
      ⟨fun h => h.elim,by rintro ⟨_,h,_⟩; exact h.elim⟩
    exact iff_of_true hem (fun hm => .inr (not_nonempty_iff_eq_empty.mp
      (fun h' => hq ⟨(K.isRelLowerSet_faces hm).1,h'⟩)))

end TopComb.CubeRips
