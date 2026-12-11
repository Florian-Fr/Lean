module

public import TopologicalFLM.Reduction
public import TopologicalFLM.Affine
public import TopologicalFLM.OpenMorse

@[expose] public section

/-!
# The topological FLM inequality

Theorem 2 of Frick, Hosseini, Myzelev, Narnapatti and Vasileuski,
*A topological Figiel–Lindenstrauss–Milman theorem and its applications*,
arXiv:2609.10402v2. The endpoint is `TopologicalFLM.topologicalFLM`.
-/

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Index of the free sublevel with the log barrier. We use the convex
Morse perturbation on the open set of nonfixed interior points. -/
theorem PairedMatrix.indexLE_sublevel [Nontrivial I] [Nontrivial J] (A : PairedMatrix I J)
    {ρ η a : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (ha : a < -ρ) :
    IndexLE (A.sublevelSwap ρ η a) (targetDim (Fintype.card I) (Fintype.card J) ρ) := by
  obtain ⟨b, hab, hb⟩ := exists_between ha
  let f : C(A.sublevel ρ η a, Z J) := ⟨fun x => center x.val, continuous_center.comp continuous_subtype_val⟩
  have hf (x : A.sublevel ρ η a) : decode (f x) = x.val := decode_center x.property.1.1.2
  refine indexLE_open_potential A.domain A.T A.T_inv A.T_mem (fun _ hx => hx.2)
    (decode ⁻¹' simplex J) (compact_decode_preimage (compact_simplex J) Subset.rfl)
    (fun _ hx => A.decode_mem hx) (zeroSum J).subtypeL Subtype.val_injective
    (A.G ρ η ∘ decode) (A.smooth_G ρ η) (fun x _ => A.G_swap ρ η (decode x))
    hab (A.compact_domain_sublevel hρ hη hb) ?_ f ?_ ?_ ?_
  · exact fun R x hx hR hp => A.morseIndex_le_target hρ hη.le (uniform J) (zeroSum J).subtypeL
      Subtype.val_injective x hx.1 (decode_sum x) R hR hp
  · intro x
    apply A.mem_domain_of_sublevel hρ hη ha
    rw [hf]; exact x.property
  · intro x
    apply decode_inj
    rw [A.decode_T, hf, hf]
    rfl
  · intro x
    simpa only [Function.comp_apply, hf] using x.property.2

/-- Core simplex estimate for arbitrary finite paired matrices. -/
theorem simplexEstimate : SimplexEstimate I J := by
  intro hI hJ A ρ hρ _
  obtain ⟨η, c, hη, hc, f, hf⟩ := A.exists_sublevel_map hρ
  exact (A.indexLE_sublevel hρ hη hc).pullback f hf

/-- Theorem 2. A nonempty finite strongly regular Hausdorff CW complex with
a fixed-point-free involution permuting its closed cells admits an equivariant
map to the sphere of dimension ⌊4 log(v) log(f)⌋. -/
theorem topologicalFLM {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]
    (h : CW.StrongRegular X) (τ : C(X, X)) (hi : Function.Involutive τ)
    (hf : ∀ x, τ x ≠ x) (hperm : CW.PermutesCells τ) :
    IndexLE τ ⌊4 * Real.log (Nat.card (CW.Vertex X)) * Real.log (Nat.card (CW.Facet X))⌋₊ :=
  CW.topologicalFLM_of_simplexEstimate h τ hi hf hperm simplexEstimate

end TopologicalFLM
