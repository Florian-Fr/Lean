import SphericalRips.RipsJoinDecThm
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Complement

/-!
# The zero slice has the homotopy type of a CW complex (Theorem `thm:join`)

Manuscript, Theorem `thm:join`: *the space `Z_r` is a (path-connected) CW complex.* We prove that
`Z_r` has CW type (`cwType_zSlice`), which is what Whitehead's theorem needs downstream
(Lemma `lem:compare`).

Under general position, a point of the realization is balanced by a tilt exactly when its support
carries a balanced probability vector (`mem_tiltSet_iff`). The faces carrying no balanced vector
form a subcomplex (`badFaces`), so `U` is the complement of a subcomplex. TauCeti's
`AbstractSimplicialComplex.complementHomotopyEquiv` identifies it, up to homotopy, with a full
subcomplex of the barycentric subdivision (no finiteness needed), and `Z ≃ U` (`uEquivZ`).
-/

noncomputable section

open Set Topology Filter Real AbstractSimplicialComplex TopComb TauCeti.SetLike
open scoped RealInnerProductSpace ContinuousMap

namespace SphericalRips.JoinDec

open Law

variable {m : ℕ} {ι : Type*} {K : AbstractSimplicialComplex ι} {E : ι → Eu m}

variable (E) in
/-- The faces carrying no balanced probability vector: a subcomplex. -/
def badFaces : PreAbstractSimplicialComplex ι := by
  classical
  exact { faces := {σ | σ.Nonempty ∧ ¬ ∃ p, IsBal E σ p}
          isRelLowerSet_faces := fun {_} hσ => ⟨hσ.1, fun {_} hτσ hτ =>
            ⟨hτ, fun ⟨p, hp⟩ => hσ.2 ⟨p, isBal_mono hp hτσ⟩⟩⟩ }

theorem mem_badFaces {σ : Finset ι} : σ ∈ badFaces E ↔ σ.Nonempty ∧ ¬ ∃ p, IsBal E σ p :=
  Iff.rfl

theorem isBal_face {σ : Finset ι} {p : ι → ℝ} (hp : IsBal E σ p) :
    IsBal (fx E σ) Finset.univ (fun i : σ => p i) := by
  refine ⟨fun i => hp.1 i, fun i hi => absurd (Finset.mem_univ i) hi, ?_, ?_⟩
  · rw [← hp.2.2.1]
    exact Finset.sum_coe_sort σ p
  · rw [← hp.2.2.2]
    exact Finset.sum_coe_sort σ fun i => p i • E i

/-- **`U` is the complement of the subcomplex of faces without balanced vectors.** -/
theorem mem_tiltSet_iff (hK : GenFaces E K) (μ : Realization K) :
    μ ∈ tiltSet E ↔ μ.1.support ∉ badFaces E := by
  classical
  have hσ := support_mem K μ
  have hne := (K.isRelLowerSet_faces hσ).1
  constructor
  · intro hU hbad
    refine (mem_badFaces.1 hbad).2 ⟨(nuPt E μ).1, ?_, fun i hi => ?_, ?_, ?_⟩
    · exact fun i => Realization.nonneg K _ i
    · rw [← support_nuPt (E := E)] at hi
      exact Finsupp.notMem_support_iff.1 hi
    · have h := Realization.sum_eq_one K (nuPt E μ)
      rw [Finsupp.sum, support_nuPt] at h
      exact h
    · have h : meanR E (nuPt E μ) = 0 := nuPt_mem_zeroSet hU
      rw [meanR, Finsupp.sum, support_nuPt] at h
      exact h
  · intro hgood
    have hp : ∃ p, IsBal E μ.1.support p := by
      by_contra h
      exact hgood (mem_badFaces.2 ⟨hne, h⟩)
    obtain ⟨p, hp⟩ := hp
    obtain ⟨-, B, hB, hpos⟩ := isTiltable_of_isBal (hK _ hσ) (isBal_face hp)
    refine (mem_tiltSet_iff_isTiltable hK hσ μ subset_rfl).2
      ⟨fq_nonneg μ, B, hB, fun i _ => ?_⟩
    exact Realization.pos_of_mem_support K μ i.2

/-- `U` has CW type: it is homotopy equivalent to a full subcomplex of the barycentric
subdivision. -/
theorem cwType_tiltSet (hK : GenFaces E K) : TauCeti.CWType (tiltSet (K := K) E) := by
  have hset : tiltSet (K := K) E = {y : Realization K | y.1.support ∉ badFaces E} := by
    ext μ
    exact mem_tiltSet_iff hK μ
  have e := (Homeomorph.setCongr hset).toHomotopyEquiv.trans
    (K.complementHomotopyEquiv (badFaces E))
  have := cwType_realization ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    K.toPreAbstractSimplicialComplex).restrict {σ : Face K | σ.1 ∉ badFaces E})
  exact e.cwType

/-- **The zero slice has CW type** (Theorem `thm:join`). -/
theorem cwType_zSl (hK : GenFaces E K) : TauCeti.CWType (ZSl E K) := by
  have := cwType_tiltSet hK
  exact (uEquivZ hK).symm.cwType

/-- **`Z_r` has the homotopy type of a CW complex** (Theorem `thm:join`). -/
theorem cwType_zSlice {n : ℕ} {D : Set (TopComb.Rips.GeoSphere n)} (hD : IsGenPos D) {r : ℝ}
    (h0 : 0 < r) :
    TauCeti.CWType (zSlice D r h0) :=
  cwType_zSl (genFaces_vrD hD r h0)

end SphericalRips.JoinDec
