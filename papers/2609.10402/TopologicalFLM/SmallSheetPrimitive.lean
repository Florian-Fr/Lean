module

public import TopologicalFLM.RoundedSingularFaces
public import TopologicalFLM.TuplePrimitives

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets.Rounding
open TopComb

open CategoryTheory TauCeti Height Height.DoubleCover
open scoped Simplicial
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

def roundedLabel : letI := OrbitCover.signs t.map t.map_involutive
    Height.DoubleCover.Label K.Realization := by
  let := OrbitCover.signs t.map t.map_involutive
  refine ⟨fun x => vertexBit t (rounded t x),fun x => ?_⟩
  change vertexBit t (rounded t (t.map x)) = _
  rw [rounded_flip,Tuples.bit_flip]

def roundedCycle : Height.Z (Sing (QuotientSpace t)) := by
  let := OrbitCover.signs t.map t.map_involutive
  exact cocycle t.principal_cover (roundedLabel t)

theorem roundedCycle_class : cl _ (roundedCycle t) = sheetClass t := by
  let := OrbitCover.signs t.map t.map_involutive
  exact class_eq_w₁ t.principal_cover (roundedLabel t)

theorem roundedCupValue (n : ℕ) (a : (Sing K.Realization) _⦋n+1⦌) :
    cycleValue (cupCycles (roundedCycle t) n) ((singMap (OrbitCover.projection t.map)).app _ a) =
      Tuples.powers (vertexBit t) (n+1) (vertices t a) := by
  let := OrbitCover.signs t.map t.map_involutive
  exact (cup_value_on_lift t.principal_cover (roundedLabel t) n a).trans
    (Tuples.powers_consecutive (vertexBit t) n (fun i => rounded t (vertexAt a i))).symm

variable [Finite V]

/-- The equivariant tuple primitive descends to a cochain on small singular simplices. -/
def localPrimitive (g : Key V → Bool) (n : ℕ) : (Cx (small t : SSet)).X n :=
  (valC _ n).symm (fun σ => Tuples.primitive t g n (vertices t (carried_lift t σ).choose))

theorem localPrimitive_lift (g : Key V → Bool) (n : ℕ) (σ : (small t : SSet) _⦋n⦌)
    (a : (Sing K.Realization) _⦋n⦌) (he : (singMap (OrbitCover.projection t.map)).app _ a = σ.val)
    (ha : (vertices t a).toFinset ∈ K) :
    valC _ n (localPrimitive t g n) σ = Tuples.primitive t g n (vertices t a) := by
  rw [localPrimitive,LinearEquiv.apply_symm_apply]
  rcases vertices_lifts t (carried_lift t σ).choose a ((carried_lift t σ).choose_spec.1.trans he.symm) with e | e
  · exact congrArg (Tuples.primitive t g n) e
  · exact (congrArg (Tuples.primitive t g n) e).trans (Tuples.primitive_flip t g n _ ha (vertices_length t a))

private theorem sign_smul (i : ℕ) (z : F) : (-1 : ℤ)^i • z = z := by
  simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,show (-1 : F) = 1 by decide,
    one_pow,one_mul]

/-- The actual singular differential of the descended cochain is the restricted cup cocycle. -/
theorem localPrimitive_delta (g : Key V → Bool) (n : ℕ)
    (hg : ∀ a ∈ K, a.card = n+2 → Satisfies g (equation t.s a)) (σ : (small t : SSet) _⦋n+1⦌) :
    valC _ (n+1) ((Cx (small t : SSet)).d n (n+1) (localPrimitive t g n)) σ =
      cycleValue (cupCycles (roundedCycle t) n) σ.val := by
  let S : SSet := small t
  obtain ⟨a,he,ha⟩ := carried_lift t σ
  have hv (i : Fin (n+2)) : (vertices t ((Sing K.Realization).δ i a)).toFinset ∈ K := by
    rw [vertices_face]
    exact Tuples.erase_carried _ ha (vertices_length t a) (i.cast (vertices_length t a).symm)
  have hf (i : Fin (n+2)) : (singMap (OrbitCover.projection t.map)).app _ ((Sing K.Realization).δ i a) =
      (S.δ i σ).val := by
    rw [SSet.δ_naturality_apply]
    exact congrArg ((Sing (QuotientSpace t)).δ i) he
  refine (cochainValuesEquiv_linearYonedaObj_d F R S n (localPrimitive t g n) σ).trans ?_
  simp only [sign_smul]
  calc
    _ = Tuples.delta (Tuples.primitive t g n) (vertices t a) := by
      rw [vertices,Tuples.delta_ofFn]
      apply Finset.sum_congr rfl
      intro i _
      refine (localPrimitive_lift t g n _ _ (hf i) (hv i)).trans ?_
      apply congrArg (Tuples.primitive t g n)
      rw [vertices_face,vertices,Tuples.erase_ofFn]
    _ = Tuples.powers (vertexBit t) (n+1) (vertices t a) :=
      Tuples.primitive_delta t g n hg _ ha (vertices_length t a)
    _ = _ := by rw [← roundedCupValue,he]

end TopologicalFLM.Algorithms.Sheets.Rounding
