import RandomThresholds.ActualRootLoops
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds
open TriComplex AbstractSimplicialComplex

namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
noncomputable local instance (P : Set F) : Fintype P := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportEdge P) := Fintype.ofFinite _
noncomputable local instance (P : Set F) : Fintype (X.SupportVertex P) := Fintype.ofFinite _

/-- A given actual filling has bounded number of DISTINCT triangular cells. -/
def ActualCycle.SmallFill {m : ℕ} (C : X.ActualCycle m) (M : ℕ) : Prop :=
  ∃ y : F → ZMod 2, X.boundary2 y = X.mod2WordChain (List.ofFn C.darts) ∧
    (univ.filter fun f => y f ≠ 0).card ≤ M

/-- The actual minimum support whose normalized type enters the root count. -/
def ActualCycle.SmallCertificate {m : ℕ} (C : X.ActualCycle m) (M : ℕ) : Prop :=
  ∃ x : F → ZMod 2, X.IsMinimumMod2Fill (X.mod2WordChain (List.ofFn C.darts)) x ∧
    ((X.supportComplex {f | x f ≠ 0}).boundary2 (K:=ZMod 2)).ker = ⊥ ∧
    (X.supportComplex {f | x f ≠ 0}).DualConnected ∧
    (X.supportComplex {f | x f ≠ 0}).normalizedChi ≤ 1 ∧
    (X.supportComplex {f | x f ≠ 0}).freeEdges.card ≤ m ∧
    (univ.filter (fun f => x f ≠ 0)).card ≤ M

/-- The geometric local-to-global compression need only supply a small fill:
minimum normalized certificates are derived from actual nullity. -/
theorem ActualCycle.smallCertificate_of_null_smallFill {m M : ℕ} (C : X.ActualCycle m)
    (hn : WordClass.mk C.walk = WordClass.id C.base) (hs : C.SmallFill X M) :
    C.SmallCertificate X M := by
  obtain ⟨y,hy,hm⟩ := hs
  obtain ⟨x,hx,hker,hdual,hchi,hfree⟩ :=
    X.minimum_certificate_of_null_cycle (by have := C.hm; omega) C.vertices C.darts
      C.vertices_inj C.edges_injective C.starts C.finishes C.base C.walk hn
  rw [C.boundary_card] at hfree
  exact ⟨x,hx,hker,hdual,hchi,hfree,(hx.2 y hy).trans hm⟩

end TriComplex

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n))

/-- Real actual root certificates are evaluated in the faithful quotient
induced by the actual partition. This definition contains no arbitrary
'bad event' or unproved probabilistic approximation. -/
def actualRootCertificate {m : ℕ} (C : (originalTriComplex K).ActualCycle m)
    (P : MergePartition (Fin n)) (hc : Function.Injective (P.classLabel ∘ C.vertices))
    (M : ℕ) : Prop := by
  let X := originalTriComplex K
  letI : Finite (X.FoldedEdge P.classLabel) := by unfold TriComplex.FoldedEdge; infer_instance
  letI : Fintype (X.FoldedEdge P.classLabel) := Fintype.ofFinite _
  letI : Fintype (X.Trigon P.classLabel) := Fintype.ofFinite _
  exact (C.project P.classLabel hc).SmallCertificate (X.digonQuotient P.classLabel) M

def actualRootSmallFill {m : ℕ} (C : (originalTriComplex K).ActualCycle m)
    (P : MergePartition (Fin n)) (hc : Function.Injective (P.classLabel ∘ C.vertices))
    (M : ℕ) : Prop := by
  let X := originalTriComplex K
  letI : Finite (X.FoldedEdge P.classLabel) := by unfold TriComplex.FoldedEdge; infer_instance
  letI : Fintype (X.FoldedEdge P.classLabel) := Fintype.ofFinite _
  letI : Fintype (X.Trigon P.classLabel) := Fintype.ofFinite _
  exact (C.project P.classLabel hc).SmallFill (X.digonQuotient P.classLabel) M

theorem actualRootCertificate_of_null_smallFill {m : ℕ} (C : (originalTriComplex K).ActualCycle m)
    (P : MergePartition (Fin n)) (hc : Function.Injective (P.classLabel ∘ C.vertices))
    (M : ℕ) (hn : WordClass.mk (C.project P.classLabel hc).walk =
      WordClass.id (C.project P.classLabel hc).base)
    (hs : actualRootSmallFill K C P hc M) : actualRootCertificate K C P hc M := by
  let X := originalTriComplex K
  letI : Finite (X.FoldedEdge P.classLabel) := by unfold TriComplex.FoldedEdge; infer_instance
  letI : Fintype (X.FoldedEdge P.classLabel) := Fintype.ofFinite _
  letI : Fintype (X.Trigon P.classLabel) := Fintype.ofFinite _
  exact TriComplex.ActualCycle.smallCertificate_of_null_smallFill
    (X.digonQuotient P.classLabel) (C.project P.classLabel hc) hn hs

/-- The only compression premise needed for the final deterministic
contradiction: a null projected root has small actual cellular filling. -/
theorem actual_root_nontrivial_of_no_certificate {m : ℕ} (C : (originalTriComplex K).ActualCycle m)
    (P : MergePartition (Fin n)) (hc : Function.Injective (P.classLabel ∘ C.vertices))
    (M : ℕ)
    (hcompress : WordClass.mk (C.project P.classLabel hc).walk =
      WordClass.id (C.project P.classLabel hc).base → actualRootSmallFill K C P hc M)
    (hbad : ¬ actualRootCertificate K C P hc M) :
    Nontrivial (FundamentalGroup K.Realization (AbstractSimplicialComplex.vertex K C.base)) := by
  apply fundamentalGroup_nontrivial_of_projected_root K P C hc
  intro hn
  exact hbad (actualRootCertificate_of_null_smallFill K C P hc M hn (hcompress hn))

end RandomThresholds
