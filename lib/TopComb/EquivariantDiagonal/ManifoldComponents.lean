module

public import TopComb.EquivariantDiagonal.ManifoldClasses

/-!
# Cochains near the diagonal and the components of a space

Let `M` be a locally connected space. A singular simplex of `M × M` that is not contained in the
complement of the diagonal has its image in `C × C` for a component `C` of `M`. Hence a cochain
that vanishes on the simplices in the complement of the diagonal is determined by its restrictions
to the sets `C × C` (`TopComb.EquivariantDiagonal.eq_zero_of_components`), and these restrictions
can be prescribed (`TopComb.EquivariantDiagonal.exists_of_components`). A cochain is a relative
coboundary if its restrictions to all sets `C × C` are relative coboundaries (`cob_of_components`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set TauCeti Simplicial Opposite TopComb TopComb.InvolutionDegree Topology
open TopologicalSpace

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

section Push

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

theorem simp_ext {σ τ : Simp X n} (h : ∀ v, σ.map v = τ.map v) : σ = τ :=
  ((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext h)

theorem simp_push_apply (f : C(X, Y)) (σ : Simp X n) (v) :
    (Simp.push f σ).map v = f (σ.map v) :=
  DFunLike.congr_fun (Simp.map_push f σ) v

/-- A simplex whose image lies in the range of an embedding lifts. -/
theorem exists_push_eq {f : C(X, Y)} (hf : IsEmbedding f) {σ : Simp Y n}
    (h : range σ.map ⊆ range f) : ∃ τ : Simp X n, Simp.push f τ = σ := by
  choose g hg using fun v => h (mem_range_self (f := σ.map) v)
  let τ : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) := ⟨g, hf.continuous_iff.2 (by
    rw [show f ∘ g = σ.map from funext hg]
    exact σ.map.continuous)⟩
  let τ' : Simp X n := ((TopCat.of X).toSSetObjEquiv _).symm τ
  have hτ : τ'.map = τ := Equiv.apply_symm_apply _ _
  refine ⟨τ', simp_ext fun v => ?_⟩
  rw [simp_push_apply, hτ]
  exact hg v

end Push

variable {M : Type} [TopologicalSpace M] [LocallyConnectedSpace M] {n : ℕ}

/-- A component of `M`, as an open subset. -/
def comp (c : ConnectedComponents M) : Opens M :=
  ⟨ConnectedComponents.mk ⁻¹' {c}, (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩

theorem mem_comp_iff {c : ConnectedComponents M} {x : M} :
    x ∈ comp c ↔ ConnectedComponents.mk x = c := Iff.rfl

instance (c : ConnectedComponents M) : ConnectedSpace (comp c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  refine isConnected_iff_connectedSpace.1 ?_
  change IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

/-- The inclusion of an open subset. -/
def openIncl (U : Opens M) : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of `U × U` in `M × M`. -/
def sqIncl (U : Opens M) : C(U × U, M × M) :=
  ⟨Prod.map Subtype.val Subtype.val, continuous_subtype_val.prodMap continuous_subtype_val⟩

omit [LocallyConnectedSpace M] in
theorem isEmbedding_sqIncl (U : Opens M) : IsEmbedding (sqIncl U) :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

omit [LocallyConnectedSpace M] in
theorem sqIncl_mem_offDiag {U : Opens M} {z : U × U} : sqIncl U z ∈ offDiag M ↔ z ∈ offDiag U :=
  not_congr Subtype.ext_iff.symm

omit [LocallyConnectedSpace M] in
theorem mapsTo_sqIncl (U : Opens M) : MapsTo (sqIncl U) (offDiag U) (offDiag M) :=
  fun _ h => sqIncl_mem_offDiag.2 h

/-- The simplices in the squares of the components are different for different components. -/
theorem push_sqIncl_injective : Function.Injective
    fun p : Σ c : ConnectedComponents M, Simp (comp c × comp c) n =>
      Simp.push (sqIncl (comp p.1)) p.2 := by
  rintro ⟨c, τ⟩ ⟨c', τ'⟩ h
  have h1 : ∀ v, sqIncl (comp c) (τ.map v) = sqIncl (comp c') (τ'.map v) := fun v => by
    have h2 := DFunLike.congr_fun (congrArg Simp.map h) v
    rwa [simp_push_apply, simp_push_apply] at h2
  obtain rfl : c = c' := by
    let v : Convexity.StdSimplex ℝ (Fin (n + 1)) := Classical.arbitrary _
    have h3 : ((τ.map v).1 : M) = (τ'.map v).1 := congrArg Prod.fst (h1 v)
    rw [← mem_comp_iff.1 (τ.map v).1.2, h3]
    exact mem_comp_iff.1 (τ'.map v).1.2
  exact congrArg _ (simp_ext fun v => (isEmbedding_sqIncl _).injective (h1 v))

/-- A simplex that meets the diagonal lies in the square of a component. -/
theorem exists_component (σ : Simp (M × M) n) (h : ¬ range σ.map ⊆ offDiag M) :
    ∃ (c : ConnectedComponents M) (τ : Simp (comp c × comp c) n),
      Simp.push (sqIncl (comp c)) τ = σ := by
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := not_subset.1 h
  have hv' : (σ.map v).1 = (σ.map v).2 := not_not.1 hv
  refine ⟨ConnectedComponents.mk (σ.map v).1, exists_push_eq (isEmbedding_sqIncl _) ?_⟩
  have h1 : ∀ g : C(M × M, M), ∀ w, ConnectedComponents.mk (g (σ.map w)) =
      ConnectedComponents.mk (g (σ.map v)) := fun g w => by
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    refine (isPreconnected_range (g.comp σ.map).continuous).subset_connectedComponent
      (mem_range_self v) (mem_range_self w)
  rintro _ ⟨w, rfl⟩
  refine ⟨(⟨(σ.map w).1, h1 ⟨Prod.fst, continuous_fst⟩ w⟩,
    ⟨(σ.map w).2, (h1 ⟨Prod.snd, continuous_snd⟩ w).trans ?_⟩), rfl⟩
  exact congrArg _ hv'.symm

/-- A cochain that vanishes off the diagonal and on the squares of all components is zero. -/
theorem eq_zero_of_components {φ : Cochain (M × M) n} (hφ : Van (offDiag M) φ)
    (h : ∀ c, pull (sqIncl (comp c)) φ = 0) : φ = 0 := by
  funext σ
  by_cases hσ : range σ.map ⊆ offDiag M
  · exact van_iff.1 hφ σ hσ
  · obtain ⟨c, τ, rfl⟩ := exists_component σ hσ
    exact congrFun (h c) τ

/-- Cochains on the squares of the components that vanish off the diagonal extend. -/
theorem exists_of_components (φ : ∀ c : ConnectedComponents M, Cochain (comp c × comp c) n)
    (hφ : ∀ c, Van (offDiag (comp c)) (φ c)) :
    ∃ ψ : Cochain (M × M) n, Van (offDiag M) ψ ∧ ∀ c, pull (sqIncl (comp c)) ψ = φ c := by
  classical
  let P (σ : Simp (M × M) n) : Prop :=
    ∃ p : Σ c : ConnectedComponents M, Simp (comp c × comp c) n,
      Simp.push (sqIncl (comp p.1)) p.2 = σ
  let ψ : Cochain (M × M) n := fun σ =>
    if h : P σ then φ h.choose.1 h.choose.2 else 0
  have hψ : ∀ c τ, ψ (Simp.push (sqIncl (comp c)) τ) = φ c τ := fun c τ => by
    have h : P (Simp.push (sqIncl (comp c)) τ) := ⟨⟨c, τ⟩, rfl⟩
    have h1 : h.choose = ⟨c, τ⟩ := push_sqIncl_injective h.choose_spec
    change (if h : P _ then φ h.choose.1 h.choose.2 else 0) = _
    rw [dite_eq_left h, h1]
  refine ⟨ψ, van_iff.2 fun σ hσ => ?_, fun c => funext (hψ c)⟩
  by_cases h : P σ
  · obtain ⟨⟨c, τ⟩, rfl⟩ := h
    refine (hψ c τ).trans (van_iff.1 (hφ c) τ ?_)
    rintro _ ⟨v, rfl⟩
    refine sqIncl_mem_offDiag.1 ?_
    rw [← simp_push_apply]
    exact hσ ⟨v, rfl⟩
  · exact dite_eq_right h

/-- A cochain that vanishes off the diagonal is a relative coboundary if its restrictions to the
squares of all components are. -/
theorem cob_of_components {φ : Cochain (M × M) n} (hφ : Van (offDiag M) φ)
    (h : ∀ c, Cob (offDiag (comp c)) (pull (sqIncl (comp c)) φ)) : Cob (offDiag M) φ := by
  cases n with
  | zero => exact eq_zero_of_components hφ h
  | succ n =>
    choose w hw hd using h
    obtain ⟨ψ, h1, h2⟩ := exists_of_components w hw
    refine ⟨ψ, h1, ?_⟩
    have h3 : cobd n ψ + φ = 0 := by
      refine eq_zero_of_components (VanishesOn.add (VanishesOn.cobd h1) hφ) fun c => ?_
      have h4 : cobd n (w c) = pull (sqIncl (comp c)) φ := hd c
      rw [pull_add, ← cobd_pull, h2, h4, cochain_add_self]
    funext σ
    exact CharTwo.add_eq_zero.1 (congrFun h3 σ)

end TopComb.EquivariantDiagonal
