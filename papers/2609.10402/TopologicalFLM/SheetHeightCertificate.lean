module

public import TopologicalFLM.OrbitSingularFaces
import all TopologicalFLM.SheetElimination

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets

open CategoryTheory TauCeti Height Height.DoubleCover
open scoped Simplicial
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

/-- Evaluate a singular cochain on the quotient simplex associated to a face of its degree. -/
def faceValue (n : ℕ) (u : (Cx (Sing (QuotientSpace t))).X n) (a : Finset V) : F := by
  classical
  exact if h : a ∈ K ∧ a.card = n+1 then valC _ n u (orbitSimplex t a h.1 h.2) else 0

theorem faceValue_eq (n : ℕ) (u : (Cx (Sing (QuotientSpace t))).X n) {a : Finset V}
    (ha : a ∈ K) (h : a.card = n+1) : faceValue t n u a = valC _ n u (orbitSimplex t a ha h) := by
  classical
  rw [faceValue,dite_eq_left (And.intro ha h)]

theorem faceValue_flip (n : ℕ) (u : (Cx (Sing (QuotientSpace t))).X n) (a : Finset V) :
    faceValue t n u (a.image t.s) = faceValue t n u a := by
  have hc := Finset.card_image_of_injective a t.s.injective
  have he : (a.image t.s).image t.s = a := by
    rw [Finset.image_image,show t.s ∘ t.s = id from funext t.ss, Finset.image_id]
  have iff' : a.image t.s ∈ K ↔ a ∈ K := ⟨fun h => he ▸ t.simplicial _ h, t.simplicial a⟩
  by_cases h : a ∈ K ∧ a.card = n+1
  · rw [faceValue_eq t _ _ (iff'.2 h.1) (hc.trans h.2),faceValue_eq t _ _ h.1 h.2,orbitSimplex_flip]
  · have hh : ¬(a.image t.s ∈ K ∧ (a.image t.s).card = n+1) := by simpa only [iff',hc] using h
    simp only [faceValue,hh,h,dite_false]

private theorem sign_smul (i : ℕ) (z : F) : (-1 : ℤ)^i • z = z := by
  simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,show (-1 : F) = 1 by decide,
    one_pow,one_mul]

/-- Restricting a singular coboundary to an orbit face is the sum of its codimension-one faces. -/
theorem coboundary_on_face (n : ℕ) (u : (Cx (Sing (QuotientSpace t))).X n)
    (a : Finset V) (ha : a ∈ K) (h : a.card = n+2) :
    valC _ (n+1) ((Cx (Sing (QuotientSpace t))).d n (n+1) u) (orbitSimplex t a ha h) =
      ∑ v ∈ a, faceValue t n u (a.erase v) := by
  let v := FaceOrder.vertex t.s a h
  have inj : Function.Injective v := fun i j hi =>
    (FaceOrder.strict t ha h).injective (congrArg (FaceOrder.rank t.s) hi)
  refine (cochainValuesEquiv_linearYonedaObj_d F R (Sing (QuotientSpace t)) n u _).trans ?_
  simp only [sign_smul]
  calc
    _ = ∑ i : Fin (n+2), faceValue t n u (a.erase (v i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [orbitSimplex_face]
      exact (faceValue_eq t n u (deleted_mem t a ha h i) (deleted_card t a h i)).symm
    _ = (Finset.univ.image v).sum (fun x => faceValue t n u (a.erase x)) := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ he => inj he
    _ = _ := by rw [show Finset.univ.image v = a from FaceOrder.image_univ _ _ h]

/-- A zero singular power yields a solution of the program's orbit equations in that degree. -/
theorem exact_of_power_zero (n : ℕ) (hz : power (sheetClass t) n = 0) :
    Exact t.s K (n+1) := by
  let S := Sing (QuotientSpace t)
  let z := cupCycles (sheetCocycle t) n
  have hz' : (Cx S).homologyπ (n+1) z = 0 := by
    rw [show (Cx S).homologyπ (n+1) z = _ from cupCycles_class (sheetCocycle t) n, sheetCocycle_class,hz]
  obtain ⟨u,hu⟩ := ((Cx S).moduleCat_homologyπ_eq_zero_iff (m := n) (by simp) z).mp hz'
  let b (a : Finset V) := decide (faceValue t n u a = 1)
  have hb : Invariant t b := fun a => congrArg (fun x : F => decide (x = 1)) (faceValue_flip t n u a)
  obtain ⟨g,hg⟩ := factors_key t b hb
  refine ⟨g,fun a ha h => ?_⟩
  apply BinaryElimination.bit_inj
  change BinaryElimination.bit (((a.sort (· ≤ ·)).map (fun v => key t.s (a.erase v))).map g |>.foldl xor false) = _
  rw [BinaryElimination.bit_fold]
  simp only [List.map_map,Function.comp_def,hg,b,BinaryElimination.bit_read,
    show BinaryElimination.bit false = 0 from rfl,zero_add]
  change ((a.sort (· ≤ ·)).map fun v => faceValue t n u (a.erase v)).sum =
    BinaryElimination.bit (changes t.s (ordered t.s a))
  rw [← List.sum_toFinset _ (a.sort_nodup (· ≤ ·)), Finset.sort_toFinset,
    ← coboundary_on_face t n u a ha h, ← orbitSimplex_cupValue t a ha h]
  change valC S (n+1) ((Cx S).d n (n+1) u) _ = valC S (n+1) ((Cx S).iCycles (n+1) z) _
  rw [← hu, HomologicalComplex.moduleCat_iCycles_toCycles_apply]

/-- An inconsistent sheet system certifies a nonzero positive power in singular cohomology. -/
theorem nonzero_of_failed_system (fs : Facets V) (hp : Presents K fs) {n D : ℕ} (hn : n+1 ≤ D)
    (h : gaussian (system t.s (expand fs D) (n+1)) ≠ true) : power (sheetClass t) n ≠ 0 := by
  intro hz
  apply h
  exact (gaussian_correct _).2 ((exact_iff t.s K fs hp (n+1) D hn).2 (exact_of_power_zero t n hz))

/-- Every positive exponent returned by the executable height program is certified unconditionally. -/
theorem computed_power_nonzero (fs : Facets V) (hp : Presents K fs) (L : ℕ) :
    PowerNonzero t (sheetClass t) (compute t.s gaussian fs L) := by
  let P (n : ℕ) := gaussian (system t.s (expand fs (depth 8 L)) n) ≠ true
  change PowerNonzero t (sheetClass t) (Nat.findGreatest P (depth 8 L))
  generalize he : Nat.findGreatest P (depth 8 L) = k
  cases k with
  | zero => trivial
  | succ n =>
    apply nonzero_of_failed_system t fs hp (D := depth 8 L)
    · exact he ▸ Nat.findGreatest_le (P := P) _
    · exact Nat.findGreatest_of_ne_zero he (Nat.succ_ne_zero _)

end TopologicalFLM.Algorithms.Sheets
