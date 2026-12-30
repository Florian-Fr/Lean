module

public import TopComb.ExteriorRank.CycleForm

@[expose] public section

/-!
# The rank of cycle forms on robustly conic complexes

Let `S` be a down-closed family of finite sets that is robustly conic with parameters
`(supportBound (2D) + D, 2D + 3)`, and let `F` be a field of characteristic `2`.

* `robust_cycle_form_rank`: for every iterated link of `S` and every cycle form on it, the rank of
  the form is at least `coeffA d · f_d - coeffB d · f_{d-1}` in terms of the face numbers.
* `robust_conic_additive_rank`: every cycle form `P` on `S` in dimension `D` satisfies
  `coeffA D · f_D(S) - coeffB D · f_{D-1}(S) ≤ rank P.B`.
* `robust_conic_face_count_of_rank_bound`: hence an upper bound on the rank of some cycle form
  gives an upper bound on the face numbers.

The proof combines the link recurrence (`TopComb.ExteriorRank.face_rank_step_bound`), the ambient
lifts of `TopComb.ExteriorRank.Ambient` and the subset resultant rank comparison of
`TopComb.DisjointRank`.
-/

noncomputable section
open Finset Finsupp TopComb.SetChain
open scoped BigOperators Classical
open Finset
open scoped BigOperators
open Matrix
open Finset Matrix TopComb.DisjointRank
open Finset Finsupp TopComb.SetChain Matrix
open Finset Finsupp TopComb.SetChain Matrix TopComb.ExteriorRank.Ambient
open Finset Matrix Finsupp TopComb.SetChain TopComb.ExteriorRank.Ambient TopComb.DisjointRank
open Finset Finsupp TopComb.SetChain Matrix TopComb.DisjointRank TopComb.ExteriorRank.Ambient

noncomputable section
open Finset Finsupp TopComb.SetChain Matrix TopComb.ExteriorRank.Ambient
open scoped BigOperators Classical
namespace TopComb.ExteriorRank
universe u
variable {α F : Type u} [Fintype α] [LinearOrder α] [Field F] [CharP F 2]

omit [Fintype α] [LinearOrder α] [CharP F 2] in
lemma singleton_face_disjoint {S : Set (Finset α)} (P Q : Face S 1) (h : P≠Q) :
    Disjoint P.val Q.val := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp P.property.2
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp Q.property.2
  have hn : p≠q := fun he=>h (Subtype.ext (hp.trans (he ▸ hq.symm)))
  rw [hp,hq]
  exact Finset.disjoint_singleton.mpr hn

/-- In degree one, every singleton diagonal entry is detected by a triangle. -/
theorem base_overlap_identity (S : Set (Finset α)) (hS : ∀ s∈S,∀ t⊆s,t∈S)
    (hcone : Conic S 2)
    (P : CycleForm (F:=F) S 1)
    (L : Matrix (Face S 1) (Face S 1) F)
    (hL : ∀ A C,Disjoint A.val C.val→L A C=0)
    (hrel : P.T.transpose*L*P.T=P.B) :
    L=1 := by
  classical
  have hdiag (R : Face S 1) : L R R=1 := by
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp R.property.2
    obtain ⟨a,ha,haCone⟩ := hcone R.val (by rw [R.property.2]; omega)
    have hAv : a≠v := by rw [hv] at ha; simpa using ha
    let W := insert a R.val
    have hWS : W∈S := haCone _ R.property.1 Finset.Subset.rfl
    have hWc : W.card=2 := by rw [show W=insert a R.val from rfl,
      Finset.card_insert_of_notMem ha,R.property.2]
    obtain ⟨b,hb,hbCone⟩ := hcone W (by omega)
    have hbW : insert b W∈S := hbCone _ hWS Finset.Subset.rfl
    have hbV : b≠v := fun he=>hb (by rw [he]; change v∈insert a R.val; rw [hv]; simp)
    have hbA : b≠a := fun he=>hb (by rw [he]; exact Finset.mem_insert_self _ _)
    let J : Finset α := {a,b}
    have hJ : J.card=2*1 := by
      change (insert a ({b}:Finset α)).card=2
      rw [Finset.card_insert_of_notMem (by simpa using Ne.symm hbA),Finset.card_singleton]
    have hvJ : v∉J := by
      change v∉insert a {b}
      simp [Ne.symm hAv,Ne.symm hbV]
    have hvJS : insert v J∈S := by
      have he : insert v J=insert b W := by
        ext x
        simp [J,W,hv,or_comm,or_left_comm]
      rw [he]
      exact hbW
    have hbJ : b∈J := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have he := fullEval_high_C2 hS (by omega : 0<(1:ℕ)) P.T P.B P.R P.boundary_R P.C2
      L hrel J hJ v b hvJ hvJS hbJ
    let A₀ : HighPart J 0 b := ⟨{b},Finset.singleton_subset_iff.mpr hbJ,by simp,by simp⟩
    have hu (A : HighPart J 0 b) : A=A₀ := by
      apply Subtype.ext
      symm
      exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr A.property.2.2)
        (by rw [A.property.2.1,Finset.card_singleton])
    have hsingle : (∑ A : HighPart J 0 b,
        fullEval (extendMatrix S 1 L) (bdFace F (insert v A.val))
          (bdFace F (insert v (J\A.val)))) =
        fullEval (extendMatrix S 1 L) (bdFace F (insert v A₀.val))
          (bdFace F (insert v (J\A₀.val))) := by
      rw [Finset.sum_eq_single_of_mem A₀ (Finset.mem_univ _) (by
        intro A _ hn; exact False.elim (hn (hu A)))]
    have he' : fullEval (extendMatrix S 1 L) (bdFace F (insert v {b}))
          (bdFace F (insert v {a}))=1 := by
      have hdiff : J\{b}={a} := by
        change (insert a {b})\{b}={a}
        ext x
        simp [Ne.symm hbA]
      change (∑ A : HighPart J 0 b,fullEval (extendMatrix S 1 L)
        (bdFace F (insert v A.val)) (bdFace F (insert v (J\A.val))))=1 at he
      rw [hsingle] at he
      change fullEval (extendMatrix S 1 L) (bdFace F (insert v {b}))
        (bdFace F (insert v (J\{b})))=1 at he
      rw [hdiff] at he
      exact he
    rw [fullEval_anchor_boundary _ (extendMatrix_overlap _ _ _ hL) v {b} {a}
      (by simpa using Ne.symm hbV) (by simpa using Ne.symm hAv)
      (Finset.disjoint_singleton.mpr hbA)] at he'
    simp only [Finset.sum_singleton,Finset.erase_singleton] at he'
    change extendMatrix S 1 L ({v}:Finset α) {v}=1 at he'
    rw [← hv] at he'
    simpa only [extendMatrix_face] using he'
  ext A C
  by_cases he : A=C
  · subst C
    rw [Matrix.one_apply_eq,hdiag]
  · rw [Matrix.one_apply_ne he,hL _ _ (singleton_face_disjoint A C he)]

/-- The elementary support cutoff is certainly at least n+2 when n>0. -/
lemma supportBound_ge_linear (n : ℕ) : n+1≤supportBound n := by
  cases n with
  | zero => simp [supportBound]
  | succ n => rw [supportBound]; omega

lemma supportBound_ge_linear_strict (n : ℕ) (hn : 0<n) : n+2≤supportBound n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [supportBound]
    have hpos : 0<supportBound n := by have h := supportBound_ge_linear n; omega
    have hprod : 1≤(n+1)*supportBound n := by
      have hp : 0<(n+1)*supportBound n := by positivity
      omega
    omega

omit [Fintype α] in
/-- Every eligible iterated link has enough ordinary conicity for the local
C1/C2 anchor choices. -/
lemma robust_link_conic_small (S : Set (Finset α)) (D d : ℕ)
    (hd0 : 0<d) (hd : d≤D)
    (h : RobustConic S (supportBound (2*D)+D) (2*D+3))
    (T : Finset α) (hT : T.card≤D-d) :
    Conic (Link S T) (2*d+2) := by
  have hs := supportBound_ge_linear_strict (2*D) (by omega)
  have hc := link_deletion_conic S T ∅ (supportBound (2*D)+D) (2*D+3) (2*d+2)
    h (by omega) (by simp)
  have he : deletion (Link S T) ∅ = Link S T := by ext s; simp [deletion]
  rw [he] at hc
  exact hc

omit [Fintype α] in
/-- A link of a link is the link of the enlarged face. -/
lemma link_link_singleton (S : Set (Finset α)) (T : Finset α)
    (v : Vertex (Link S T)) :
    Link (Link S T) {v.val}=Link S (insert v.val T) := by
  have hvT : v.val∉T := by
    have h := v.property
    change Disjoint T ({v.val}:Finset α) ∧ T∪{v.val}∈S at h
    simpa using h.1
  ext s
  change Disjoint ({v.val}:Finset α) s ∧
    (Disjoint T ({v.val}∪s) ∧ T∪({v.val}∪s)∈S) ↔
    Disjoint (insert v.val T) s ∧ insert v.val T∪s∈S
  have he : T∪({v.val}∪s)=insert v.val T∪s := by
    ext x
    simp
  rw [he,Finset.disjoint_union_right,Finset.disjoint_insert_left]
  simp only [Finset.disjoint_singleton_left,Finset.disjoint_singleton_right,hvT]
  tauto

end TopComb.ExteriorRank


noncomputable section
open Finset Matrix TopComb.DisjointRank
open scoped BigOperators Classical
namespace TopComb.ExteriorRank
universe u
variable {α : Type u} [Fintype α] [LinearOrder α]

/-- The additive coefficient recurrence from the concrete link rank sums. -/
theorem face_rank_step_bound (S : Set (Finset α)) (hS : ∀ s∈S,∀ t⊆s,t∈S)
    (d R : ℕ) (rv : Vertex S→ℕ)
    (hlow : ∀ v : Vertex S,coeffA (d+1)*(faceCount (Link S {v.val}) (d+1):ℝ) -
      coeffB (d+1)*(faceCount (Link S {v.val}) d:ℝ) ≤ (rv v:ℝ))
    (hr : (∑ v,rv v)≤gamma (d+2)*(R+2*faceCount S (d+1))) :
    coeffA (d+2)*(faceCount S (d+2):ℝ) -
      coeffB (d+2)*(faceCount S (d+1):ℝ)≤(R:ℝ) := by
  have hsum := Finset.sum_le_sum (fun v (_ : v∈(Finset.univ : Finset (Vertex S))) => hlow v)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
  have hA : (∑ v : Vertex S,(faceCount (Link S {v.val}) (d+1):ℝ)) =
      (d+2:ℝ)*(faceCount S (d+2):ℝ) := by exact_mod_cast sum_link_faceCount S hS (d+1)
  have hB : (∑ v : Vertex S,(faceCount (Link S {v.val}) d:ℝ)) =
      (d+1:ℝ)*(faceCount S (d+1):ℝ) := by exact_mod_cast sum_link_faceCount S hS d
  rw [hA,hB] at hsum
  have hr' : (∑ v : Vertex S,(rv v:ℝ))≤
      (gamma (d+2):ℝ)*((R:ℝ)+2*(faceCount S (d+1):ℝ)) := by exact_mod_cast hr
  have htotal := hsum.trans hr'
  have hg : 0<(gamma (d+2):ℝ) := by exact_mod_cast gamma_pos (by omega : 2≤d+2)
  have hdiv : (coeffA (d+1)*((d+2:ℝ)*(faceCount S (d+2):ℝ)) -
      coeffB (d+1)*((d+1:ℝ)*(faceCount S (d+1):ℝ))) / (gamma (d+2):ℝ) ≤
      (R:ℝ)+2*(faceCount S (d+1):ℝ) :=
    (div_le_iff₀ hg).mpr (by simpa only [mul_comm ((R:ℝ)+2*(faceCount S (d+1):ℝ))] using htotal)
  rw [coeffA,coeffB]
  calc
    _ = (coeffA (d+1)*((d+2:ℝ)*(faceCount S (d+2):ℝ)) -
      coeffB (d+1)*((d+1:ℝ)*(faceCount S (d+1):ℝ))) / (gamma (d+2):ℝ) -
      2*(faceCount S (d+1):ℝ) := by ring
    _ ≤ _ := by linarith only [hdiv]

section Transport
variable {F : Type u} [Field F]

lemma cycleForm_transport_rank {S K : Set (Finset α)} (h : S=K) (d : ℕ)
    (P : CycleForm (F:=F) S d) :
    ∃ Q : CycleForm (F:=F) K d,Q.B.rank=P.B.rank := by
  subst K
  exact ⟨P,rfl⟩

end Transport

/-- The actual field-uniform rank theorem on iterated links of a robust-conic
simplicial complex. The additive face lower bound uses the elementary support
cutoff `supportBound`; a linear conicity cutoff would need a separate connectivity theorem
(Barmak's). No deletion exactness, ambient lift, or link rank recurrence is assumed. -/
theorem robust_cycle_form_rank (S : Set (Finset α))
    (hS : ∀ s∈S,∀ t⊆s,t∈S) (D : ℕ)
    (h : RobustConic S (supportBound (2*D)+D) (2*D+3)) :
    ∀ d,0<d→d≤D→∀ T : Finset α,T.card≤D-d→
    ∀ (F : Type u) [Field F] [CharP F 2], ∀ P : CycleForm (F:=F) (Link S T) d,
      coeffA d*(faceCount (Link S T) d:ℝ) -
        coeffB d*(faceCount (Link S T) (d-1):ℝ)≤(P.B.rank:ℝ) := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ d ih =>
    intro hd0 hd T hT F _ _ P
    let K := Link S T
    have hK : ∀ s∈K,∀ t⊆s,t∈K := link_down S T hS
    cases d with
    | zero =>
      obtain ⟨L,hL,hrel,hr⟩ := form_overlap_lift hS D 1 hd h T hT P
      have hcone := robust_link_conic_small S D 1 hd0 hd h T hT
      have hcone2 : Conic K 2 := fun U hU=>hcone U (by omega)
      have he : L=1 := base_overlap_identity K hK hcone2 P L hL hrel
      rw [he,Matrix.rank_one] at hr
      have hr' : (faceCount K 1:ℝ)≤(P.B.rank:ℝ)+2*(faceCount K 0:ℝ) := by exact_mod_cast hr
      change coeffA 1*(faceCount K 1:ℝ)-coeffB 1*(faceCount K 0:ℝ)≤(P.B.rank:ℝ)
      rw [coeffA,coeffB]
      linarith only [hr']
    | succ d =>
      change CycleForm (F:=F) K (d+2) at P
      have hd' : d+2≤D := hd
      obtain ⟨L,hL,hrel,hr⟩ := form_overlap_lift hS D (d+2) hd' h T hT P
      have hcone := robust_link_conic_small S D (d+2) (by omega) hd' h T hT
      let E := GenericField F α
      let f : F→+*E := algebraMap F E
      have : CharP E 2 := charP_of_injective_ringHom f.injective 2
      obtain ⟨Z,hZ,hZrank⟩ := isolated_symmetrized_link_ranks L hL
      have H (v : Vertex K) : ∃ Q : CycleForm (F:=E) (Link K {v.val}) (d+1),
          Q.B.rank ≤ (Z v+(Z v).transpose).rank :=
        completed_link_form K hK (d+1) (by omega)
          (fun U hU=>hcone U (by omega)) P L hL hrel f v (Z v) (hZ v)
      choose Q hQ using H
      have hlow (v : Vertex K) :
          coeffA (d+1)*(faceCount (Link K {v.val}) (d+1):ℝ) -
          coeffB (d+1)*(faceCount (Link K {v.val}) d:ℝ) ≤ ((Q v).B.rank:ℝ) := by
        have ht : v.val∉T := by
          have hv := v.property
          change Disjoint T ({v.val}:Finset α) ∧ T∪{v.val}∈S at hv
          simpa using hv.1
        have hcard : (insert v.val T).card≤D-(d+1) := by
          rw [Finset.card_insert_of_notMem ht]
          omega
        have he := link_link_singleton S T v
        obtain ⟨q,hq⟩ := cycleForm_transport_rank he (d+1) (Q v)
        have hq' := ih (by omega : 0<d+1) (by omega : d+1≤D)
          (insert v.val T) hcard E q
        change coeffA (d+1)*(faceCount (Link S (insert v.val T)) (d+1):ℝ) -
          coeffB (d+1)*(faceCount (Link S (insert v.val T)) d:ℝ) ≤ (q.B.rank:ℝ) at hq'
        rw [hq,← he] at hq'
        exact hq'
      have hsum : (∑ v : Vertex K,(Q v).B.rank)≤gamma (d+2)*(P.B.rank+2*faceCount K (d+1)) := by
        calc
          _ ≤ ∑ v : Vertex K,(Z v+(Z v).transpose).rank :=
            Finset.sum_le_sum (fun v _=>hQ v)
          _ ≤ gamma (d+2)*L.rank := hZrank
          _ ≤ _ := Nat.mul_le_mul_left _ hr
      exact face_rank_step_bound K hK d P.B.rank (fun v=>(Q v).B.rank) hlow hsum

/-- In particular the actual cycle form of the original robust-conic family
satisfies the face bound (assuming the empty face is included, as usual). -/
theorem robust_conic_additive_rank (S : Set (Finset α))
    (hS : ∀ s∈S,∀ t⊆s,t∈S) (D : ℕ) (hD : 0<D)
    (h : RobustConic S (supportBound (2*D)+D) (2*D+3))
    (F : Type u) [Field F] [CharP F 2] (P : CycleForm (F:=F) S D) :
    coeffA D*(faceCount S D:ℝ)-coeffB D*(faceCount S (D-1):ℝ)≤(P.B.rank:ℝ) := by
  have he : S=Link S ∅ := by ext s; simp [Link]
  obtain ⟨Q,hq⟩ := cycleForm_transport_rank he D P
  have hQ := robust_cycle_form_rank S hS D h D hD (by omega) ∅ (by simp) F Q
  rw [hq] at hQ
  simpa only [← he] using hQ

/-- Algebraic face-count estimate in the presence of any admissible
cycle-form whose rank is bounded by an ambient parameter β. A geometric
application must construct this form separately (for example from an intersection
pairing). -/
theorem robust_conic_face_count_of_rank_bound (S : Set (Finset α))
    (hS : ∀ s∈S,∀ t⊆s,t∈S) (D : ℕ) (hD : 0<D)
    (h : RobustConic S (supportBound (2*D)+D) (2*D+3))
    (F : Type u) [Field F] [CharP F 2] (P : CycleForm (F:=F) S D)
    (β : ℕ) (hβ : P.B.rank≤β) :
    (faceCount S D:ℝ) ≤ ((β:ℝ)+3*(faceCount S (D-1):ℝ))/coeffA D := by
  have hRank := robust_conic_additive_rank S hS D hD h F P
  have hβ' : (P.B.rank:ℝ)≤(β:ℝ) := by exact_mod_cast hβ
  have hB := (coeffB_bounds D hD).2
  have hMul := mul_le_mul_of_nonneg_right hB (by positivity : 0≤(faceCount S (D-1):ℝ))
  apply (le_div_iff₀ (coeffA_pos D hD)).mpr
  rw [mul_comm (faceCount S D:ℝ)]
  linarith only [hRank,hβ',hMul]

end TopComb.ExteriorRank
