import RandomThresholds.TopologySheetComponents
import RandomThresholds.TopologyParity

/-! Euler characteristic bound for actual closed, dual-connected
degree-two caps, derived directly from their cellular chain maps. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F K : Type*} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [Field K]

theorem boundary_range_path {a b : V} {w : List (Dart E)} (h : X.Walk a b w) :
    (Pi.single b 1 - Pi.single a 1 : V → K) ∈ (X.boundary1 (K:=K)).range := by
  induction h with
  | nil => simp
  | cons d h ih =>
    have hd : (Pi.single (X.finish d) 1 - Pi.single (X.start d) 1 : V → K) ∈
        (X.boundary1 (K:=K)).range :=
      ⟨X.dartChain d,X.boundary1_dart d⟩
    have H := (X.boundary1 (K:=K)).range.add_mem hd ih
    convert H using 1
    abel

/-- Connectedness gives rank at least |V|-1 in the actual degree-one
boundary operator, via indexed independent vertex differences. -/
theorem boundary1_rank_lower (hc : X.GraphConnected) [Nonempty V] :
    Fintype.card V ≤ Module.finrank K (X.boundary1 (K:=K)).range + 1 := by
  classical
  let a : V := Classical.choice ‹Nonempty V›
  let U := {v : V // v ≠ a}
  let W := (X.boundary1 (K:=K)).range
  let basis (v : U) : W := ⟨Pi.single v.1 1 - Pi.single a 1,
    let ⟨p,hp⟩ := hc a v.1
    X.boundary_range_path hp⟩
  have hinj : Function.Injective (fun c : U → K => ∑ v : U, c v • basis v) := by
    intro x y h
    funext v
    have H := congrArg (fun z : W => z.1 v.1) h
    simpa [basis,Pi.single_apply,v.2,Finset.sum_ite_eq,Finset.sum_ite_eq',← Subtype.ext_iff,eq_comm] using H
  let M : (U → K) →ₗ[K] W := {
    toFun := fun c => ∑ v : U, c v • basis v
    map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intro c x; simp [smul_smul,Finset.smul_sum] }
  have H := LinearMap.finrank_le_finrank_of_injective (f:=M) hinj
  have hU : Fintype.card U = Fintype.card V - 1 := by
    have h := Fintype.card_subtype_compl (fun v : V => v = a)
    have h1 : Fintype.card {v : V // v = a} = 1 := Fintype.card_unique
    rw [h1] at h
    exact h
  simp only [Module.finrank_pi_fintype,Module.finrank_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at H
  rw [hU] at H
  exact Nat.sub_le_iff_le_add.mp H

variable (hd : ∀ e : E, X.degree e = 2)

include hd in
theorem boundary2_constant_of_cycle (hc : X.DualConnected)
    (x : (X.boundary2 (K:=ZMod 2)).ker) (f g : F) : x.1 f = x.1 g := by
  classical
  have H : ∀ f g : F, X.FaceAdj f g → x.1 f = x.1 g := by
    intro f g h
    by_cases hfg : f = g
    · rw [hfg]
    obtain ⟨e,hf,hg⟩ := h
    have hp : (Finset.univ.filter (fun h : F => X.incident e h)) = {f,g} := by
      apply Finset.eq_of_subset_of_card_le (s := {f,g})
        (fun z hz => by
          simp only [Finset.mem_insert,Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩) ?_ |>.symm
      rw [Finset.card_pair hfg]
      exact le_of_eq (hd e)
    have hh := congrFun (LinearMap.mem_ker.mp x.2) e
    change (∑ h : F, x.1 h • X.faceChain (K:=ZMod 2) h) e = 0 at hh
    rw [Finset.sum_apply] at hh
    simp only [Pi.smul_apply,smul_eq_mul,X.faceChain_modTwo,mul_ite,mul_one,mul_zero] at hh
    rw [← Finset.sum_filter,hp,Finset.sum_pair hfg] at hh
    have htwo (a b : ZMod 2) : a + b = 0 → a = b := by
      fin_cases a <;> fin_cases b <;> intro h <;> first | rfl |
        (exfalso; exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by change (0 : ZMod 2) + 1 = 0 at h; rwa [zero_add] at h))
    exact htwo _ _ hh
  have hfg := hc.2 f g
  induction hfg with
  | rel _ _ h => exact H _ _ h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

include hd in
/-- Every mod-two cycle has constant face coefficients. -/
theorem boundary2_rank_ker_le_one (hc : X.DualConnected) :
    Module.finrank (ZMod 2) (X.boundary2 (K:=ZMod 2)).ker ≤ 1 := by
  classical
  obtain ⟨⟨f⟩,h⟩ := hc
  let M : (X.boundary2 (K:=ZMod 2)).ker →ₗ[ZMod 2] ZMod 2 := {
    toFun := fun x => x.1 f
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hinj : Function.Injective M := by
    intro x y hx
    apply Subtype.ext
    funext g
    exact (X.boundary2_constant_of_cycle hd ⟨⟨f⟩,h⟩ x g f).trans
      (hx.trans (X.boundary2_constant_of_cycle hd ⟨⟨f⟩,h⟩ y g f).symm)
  simpa using LinearMap.finrank_le_finrank_of_injective (f:=M) hinj

include hd in
/-- Any genuinely closed degree-two graph- and dual-connected triangular
complex has Euler characteristic at most two. -/
theorem closed_chi_le_two (hc : X.GraphConnected) (hdual : X.DualConnected) :
    X.chi ≤ 2 := by
  classical
  have : Nonempty V := ⟨X.corner (Classical.choice hdual.1) 0⟩
  let d₁ := X.boundary1 (K:=ZMod 2)
  let d₂ := X.boundary2 (K:=ZMod 2)
  have hr : d₂.range ≤ d₁.ker := by
    rintro y ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (X.boundary1_boundary2 x)
  have hm := Submodule.finrank_mono hr
  have h₁ := LinearMap.finrank_range_add_finrank_ker d₁
  have h₂ := LinearMap.finrank_range_add_finrank_ker d₂
  simp at h₁ h₂
  have hv := X.boundary1_rank_lower (K:=ZMod 2) hc
  have hf := X.boundary2_rank_ker_le_one hd hdual
  simp only [chi]
  dsimp [d₁,d₂] at hm h₁ h₂
  omega

section WeakSheet
open PreAbstractSimplicialComplex TopComb.Pseudomanifold TopComb.TriangulatedSurfaces
variable [DecidableEq F]
noncomputable local instance : Fintype X.BoundaryVertex := Fintype.ofFinite _
noncomputable local instance : Fintype X.BoundaryEdge := Fintype.ofFinite _
noncomputable local instance : Fintype X.BoundaryComponent := Fintype.ofFinite _

/-- The genuine capped weak sheet has nonnegative Euler genus. -/
theorem weak_sheet_genus_nonnegative
    (he : ∀ e : E, ∃ f i, (X.boundary f i).1 = e)
    (hv : ∀ v : V, ∃ e b, X.endpoint e b = v)
    (hd' : ∀ e : E, X.degree e = 1 ∨ X.degree e = 2)
    (hc : ∀ v, IsConnectedComplex (X.baryLink (.vertex v)))
    (hgraph : X.GraphConnected) (hdual : X.DualConnected) :
    0 ≤ 2 - X.chi - (Fintype.card X.BoundaryComponent : ℤ) := by
  classical
  have H := X.capped.closed_chi_le_two (X.capped_degree_two he hv hd' hc)
    (X.capped_graphConnected hgraph) (X.capped_dualConnected he hdual)
  rw [X.capped_euler he hv hd' hc] at H
  omega

end WeakSheet
end TriComplex
end RandomThresholds
