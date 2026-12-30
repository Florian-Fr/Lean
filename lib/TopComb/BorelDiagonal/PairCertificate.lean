module

public import TopComb.BorelDiagonal.GradedDiagonal

/-!
# Deleted-join certificates for cone sources

Mod-two chains on pairs of faces carry the product boundary `pBd` and the symmetrization `pNorm`
(identity plus swap); they are dual to the cochains on pairs of faces. A pair certificate of length
`n` on a face family `K` is a sequence `X 0, …, X n` of chains on disjoint pairs of faces of `K`,
with `X j` of total size `j + 1`, such that `pBd (X 0)` is the empty pair and
`pBd (X (j + 1)) = pNorm (X j)`: an explicit chain-level witness that the deleted join of `K` has
large mod-two Borel height.

*  `TopComb.BorelDiagonal.Pair.cone_certificate_obstruction`: a cone `K` (closed under adding the
  apex) with a pair certificate of length `d + 1` carries no periodic diagonal class of length `d`
  with value `1` at every vertex;
*  `TopComb.BorelDiagonal.Pair.no_map_cone_certificate`: hence there is no almost-disjoint augmented
  chain map defined on such a cone and supported on a target that carries such a class.
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical

namespace TopComb.BorelDiagonal
namespace Pair

variable {V : Type*} [DecidableEq V]

/-- Mod-two chains on pairs of finite sets of vertices. -/
abbrev PairChains (V : Type*) := (Finset V × Finset V) →₀ F

/-- The elementary chain of a pair of finite sets. -/
def pe (s t : Finset V) : PairChains V := Finsupp.single (s,t) 1

/-- The product boundary of chains on pairs: delete one vertex from either factor. -/
def pBd : PairChains V →ₗ[F] PairChains V :=
  Finsupp.linearCombination F (fun p => (∑ x∈p.1, pe (p.1.erase x) p.2) +
    ∑ y∈p.2, pe p.1 (p.2.erase y))

/-- The exchange of the two factors of chains on pairs. -/
def pSwap : PairChains V →ₗ[F] PairChains V :=
  Finsupp.linearCombination F (fun p=> pe p.2 p.1)

/-- The symmetrization of chains on pairs: the identity plus the exchange. -/
def pNorm : PairChains V →ₗ[F] PairChains V := LinearMap.id+pSwap

/-- The evaluation of a cochain on pairs of faces at a chain on pairs. -/
def pEval (f : Cochain V) : PairChains V →ₗ[F] F :=
  Finsupp.linearCombination F (fun p=>f p.1 p.2)

theorem pBd_e (s t : Finset V) :
    pBd (pe s t)=(∑ x∈s, pe (s.erase x) t)+∑ y∈t, pe s (t.erase y) := by
  simp [pBd,pe]

omit [DecidableEq V] in
theorem pSwap_e (s t : Finset V) : pSwap (pe s t)=pe t s := by simp [pSwap,pe]

omit [DecidableEq V] in
theorem pNorm_e (s t : Finset V) : pNorm (pe s t)=pe s t+pe t s := by simp [pNorm,pSwap_e]

omit [DecidableEq V] in
theorem pEval_e (f : Cochain V) (s t : Finset V) : pEval f (pe s t)=f s t := by
  simp [pEval,pe]

omit [DecidableEq V] in
theorem pair_sum_e (z : PairChains V) : z=∑ p∈z.support, z p • pe p.1 p.2 := by
  conv_lhs => rw [← Finsupp.sum_single z]
  unfold Finsupp.sum
  apply sum_congr rfl
  intro p hp
  simp [pe]

omit [DecidableEq V] in
theorem pair_add_self (z : PairChains V) : z+z=0 := by
  ext p
  simp [sum_self_zmod2]

theorem pBd_norm (z : PairChains V) : pBd (pNorm z)=pNorm (pBd z) := by
  have h : (pBd : PairChains V→ₗ[F] PairChains V).comp pNorm = pNorm.comp pBd := by
    ext p : 2
    obtain ⟨s,t⟩ := p
    change pBd (pNorm (pe s t))=pNorm (pBd (pe s t))
    simp only [pNorm_e,pBd_e,map_add,map_sum,sum_add_distrib]
    abel
  exact LinearMap.congr_fun h z

omit [DecidableEq V] in
theorem pNorm_norm (z : PairChains V) : pNorm (pNorm z)=0 := by
  have h : (pNorm : PairChains V→ₗ[F] PairChains V).comp pNorm=0 := by
    ext p : 2
    obtain ⟨s,t⟩ := p
    change pNorm (pNorm (pe s t))=0
    rw [pNorm_e,map_add,pNorm_e,pNorm_e,add_comm (pe t s) (pe s t),pair_add_self]
  exact LinearMap.congr_fun h z

theorem pEval_bd (f : Cochain V) (z : PairChains V) :
    pEval f (pBd z)=pEval (delta f) z := by
  have h : (pEval f).comp pBd=pEval (delta f) := by
    ext p : 2
    obtain ⟨s,t⟩ := p
    change pEval f (pBd (pe s t))=pEval (delta f) (pe s t)
    simp [pBd_e,map_sum,pEval_e,delta]
  exact LinearMap.congr_fun h z

omit [DecidableEq V] in
theorem pEval_norm (f : Cochain V) (z : PairChains V) :
    pEval f (pNorm z)=pEval (norm f) z := by
  have h : (pEval f).comp pNorm=pEval (norm f) := by
    ext p : 2
    obtain ⟨s,t⟩ := p
    change pEval f (pNorm (pe s t))=pEval (norm f) (pe s t)
    simp [pNorm_e,pEval_e,norm]
  exact LinearMap.congr_fun h z

theorem pBd_bd (z : PairChains V) : pBd (pBd z)=0 := by
  ext p
  let f : Cochain V := fun s t=>if (s,t)=p then 1 else 0
  have he (w : PairChains V) : pEval f w=w p := by
    classical
    unfold pEval
    rw [Finsupp.linearCombination_apply]
    simp only [f,Finsupp.sum,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
    by_cases h : p∈w.support
    · simp [h]
    · simp [h,Finsupp.notMem_support_iff.mp h]
  rw [← he,pEval_bd,pEval_bd,delta_delta]
  have hzero : pEval (0 : Cochain V)=0 := by ext p : 2; simp [pEval]
  rw [hzero]
  rfl

/-- A chain on pairs supported on pairs satisfying `P`. -/
def PSupp (P : Finset V × Finset V → Prop) (z : PairChains V) : Prop :=
  ∀ p∈z.support, P p

omit [DecidableEq V] in
theorem psupp_zero (P : Finset V × Finset V → Prop) : PSupp P 0 := by
  intro p hp
  simp at hp

omit [DecidableEq V] in
theorem psupp_add {P : Finset V × Finset V → Prop} {x y : PairChains V}
    (hx : PSupp P x) (hy : PSupp P y) : PSupp P (x+y) := by
  intro p hp
  by_cases h : p∈x.support
  · exact hx p h
  · apply hy p
    have h0 := Finsupp.notMem_support_iff.mp h
    have hp' := Finsupp.mem_support_iff.mp hp
    rw [Finsupp.add_apply,h0,zero_add] at hp'
    exact Finsupp.mem_support_iff.mpr hp'

omit [DecidableEq V] in
theorem psupp_sum {I : Type*} (A : Finset I) (f : I→PairChains V)
    {P : Finset V × Finset V → Prop} (hf : ∀ i∈A, PSupp P (f i)) :
    PSupp P (∑ i∈A,f i) := by
  intro p hp
  by_contra h
  apply Finsupp.mem_support_iff.mp hp
  rw [Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro i hi
  exact Finsupp.notMem_support_iff.mp (fun hp'=>h (hf i hi p hp'))

omit [DecidableEq V] in
theorem psupp_map (l : PairChains V →ₗ[F] PairChains V) {Q : Finset V × Finset V→Prop}
    {z : PairChains V} (h : ∀ p∈z.support, PSupp Q (l (pe p.1 p.2))) :
    PSupp Q (l z) := by
  intro p hp
  by_contra he
  apply Finsupp.mem_support_iff.mp hp
  calc
    _ = l (∑ b∈z.support,z b • pe b.1 b.2) p := by rw [← pair_sum_e z]
    _ = 0 := by
      rw [map_sum,Finsupp.finsetSum_apply]
      apply sum_eq_zero
      intro b hb
      rw [map_smul,Finsupp.smul_apply]
      have h0 := Finsupp.notMem_support_iff.mp (fun h'=>he (h b hb p h'))
      rw [h0,smul_zero]

omit [DecidableEq V] in
theorem psupp_e {P : Finset V × Finset V → Prop} {s t : Finset V} (h : P (s,t)) :
    PSupp P (pe s t) := by
  intro p hp
  have he : p=(s,t) := by simpa [pe] using hp
  simpa [he] using h

omit [DecidableEq V] in
theorem pEval_congr {z : PairChains V} {f g : Cochain V}
    (h : ∀ p∈z.support, f p.1 p.2=g p.1 p.2) : pEval f z=pEval g z := by
  calc
    _ = pEval f (∑ p∈z.support,z p • pe p.1 p.2) := by rw [← pair_sum_e z]
    _ = pEval g (∑ p∈z.support,z p • pe p.1 p.2) := by
      simp only [map_sum,map_smul,pEval_e]
      apply sum_congr rfl
      intro p hp
      rw [h p hp]
    _ = _ := by rw [← pair_sum_e z]

omit [DecidableEq V] in
theorem pEval_zero : pEval (0 : Cochain V)=0 := by ext p : 2; simp [pEval]

/-- A chain on pairs of faces of `K` of total size `n`. -/
def PGood (K : Set (Finset V)) (n : ℕ) (z : PairChains V) : Prop :=
  PSupp (fun p=>p.1∈K ∧ p.2∈K ∧ p.1.card+p.2.card=n) z

/-- A chain on disjoint pairs of faces of `K` of total size `n`. -/
def PDeleted (K : Set (Finset V)) (n : ℕ) (z : PairChains V) : Prop :=
  PSupp (fun p=>p.1∈K ∧ p.2∈K ∧ p.1.card+p.2.card=n ∧ Disjoint p.1 p.2) z

omit [DecidableEq V] in
theorem pdeleted_good {K : Set (Finset V)} {n : ℕ} {z : PairChains V}
    (h : PDeleted K n z) : PGood K n z := by
  intro p hp
  exact ⟨(h p hp).1,(h p hp).2.1,(h p hp).2.2.1⟩

omit [DecidableEq V] in
theorem pgood_norm {K : Set (Finset V)} {n : ℕ} {z : PairChains V}
    (h : PGood K n z) : PGood K n (pNorm z) := by
  unfold PGood
  apply psupp_map (pNorm : PairChains V→ₗ[F] PairChains V) (z:=z)
    (Q:=fun p=>p.1∈K ∧ p.2∈K ∧ p.1.card+p.2.card=n)
  intro p hp
  rw [pNorm_e]
  have he := h p hp
  exact psupp_add (psupp_e he) (psupp_e ⟨he.2.1,he.1,by simpa [Nat.add_comm] using he.2.2⟩)

omit [DecidableEq V] in
theorem pdeleted_norm {K : Set (Finset V)} {n : ℕ} {z : PairChains V}
    (h : PDeleted K n z) : PDeleted K n (pNorm z) := by
  unfold PDeleted
  apply psupp_map (pNorm : PairChains V→ₗ[F] PairChains V) (z:=z)
    (Q:=fun p=>p.1∈K ∧ p.2∈K ∧ p.1.card+p.2.card=n ∧ Disjoint p.1 p.2)
  intro p hp
  rw [pNorm_e]
  have he := h p hp
  exact psupp_add (psupp_e he) (psupp_e ⟨he.2.1,he.1,by
      simpa [Nat.add_comm] using he.2.2.1,he.2.2.2.symm⟩)

omit [DecidableEq V] in
theorem pEval_deleted_zero {K : Set (Finset V)} {n : ℕ} {z : PairChains V}
    {f : Cochain V} (hz : PDeleted K n z) (hf : RelativeOn K f) : pEval f z=0 := by
  rw [← show pEval (0 : Cochain V) z=0 by rw [pEval_zero]; rfl]
  apply pEval_congr
  intro p hp
  have h := hz p hp
  exact hf _ h.1 _ h.2.1 h.2.2.2

omit [DecidableEq V] in
theorem pEval_eqOnFaces {K : Set (Finset V)} {n : ℕ} {z : PairChains V}
    {f g : Cochain V} (hz : PGood K n z) (h : EqOnFaces K f g) : pEval f z=pEval g z := by
  apply pEval_congr
  intro p hp
  exact h _ (hz p hp).1 _ (hz p hp).2.1

/-- Coning the first factor of chains on pairs from the vertex `v`. -/
def pCone (v : V) : PairChains V →ₗ[F] PairChains V :=
  Finsupp.linearCombination F (fun p=> if v∈p.1 then 0 else pe (insert v p.1) p.2)

theorem pCone_e (v : V) (s t : Finset V) :
    pCone v (pe s t)=if v∈s then 0 else pe (insert v s) t := by simp [pCone,pe]

theorem pCone_good (K : Set (Finset V)) (v : V)
    (hK : ∀ s∈K, insert v s∈K) {n : ℕ} {z : PairChains V} (hz : PGood K n z) :
    PGood K (n+1) (pCone v z) := by
  unfold PGood
  apply psupp_map (pCone v) (z:=z)
    (Q:=fun p=>p.1∈K ∧ p.2∈K ∧ p.1.card+p.2.card=n+1)
  intro p hp
  rw [pCone_e]
  split
  · exact psupp_zero _
  · rename_i he
    have h := hz p hp
    exact psupp_e ⟨hK _ h.1,h.2.1,by
      change (insert v p.1).card + p.2.card=n+1
      rw [card_insert_of_notMem he]
      have := h.2.2
      omega⟩

theorem pCone_contract (v : V) (z : PairChains V) :
    pBd (pCone v z)+pCone v (pBd z)=z := by
  classical
  have h : (pBd : PairChains V→ₗ[F] PairChains V).comp (pCone v)+(pCone v).comp pBd=LinearMap.id :=
      by
    ext p : 2
    obtain ⟨s,t⟩ := p
    change pBd (pCone v (pe s t))+pCone v (pBd (pe s t))=pe s t
    by_cases hv : v∈s
    · rw [pCone_e,ite_eq_left hv,map_zero,zero_add,pBd_e,map_add,map_sum,map_sum]
      have h1 : (∑ x∈s,pCone v (pe (s.erase x) t))=pe s t := by
        rw [Finset.sum_eq_single v]
        · rw [pCone_e,ite_eq_right (notMem_erase _ _),insert_erase hv]
        · intro x hx hne
          simp [pCone_e,mem_erase.mpr ⟨Ne.symm hne,hv⟩]
        · intro hne
          exact (hne hv).elim
      have h2 : (∑ y∈t,pCone v (pe s (t.erase y)))=0 := by
        apply sum_eq_zero
        intro y hy
        simp [pCone_e,hv]
      rw [h1,h2,add_zero]
    · rw [pCone_e,ite_eq_right hv,pBd_e,pBd_e,map_add,map_sum,map_sum,sum_insert hv,erase_insert hv]
      have h1 : (∑ x∈s, pe ((insert v s).erase x) t)=
        ∑ x∈s, pCone v (pe (s.erase x) t) := by
        apply sum_congr rfl
        intro x hx
        have hne : v≠x := fun h=>hv (h.symm ▸ hx)
        rw [erase_insert_of_ne hne,pCone_e,ite_eq_right (fun h=>hv (mem_erase.mp h).2)]
      have h2 : (∑ y∈t, pe (insert v s) (t.erase y))=
        ∑ y∈t,pCone v (pe s (t.erase y)) := by
        apply sum_congr rfl
        intro y hy
        simp [pCone_e,hv]
      rw [h1,h2,add_assoc]
      calc
        _ = pe s t + (((∑ x∈s, pCone v (pe (s.erase x) t)) +
          ∑ y∈t, pCone v (pe s (t.erase y)))+
          ((∑ x∈s, pCone v (pe (s.erase x) t))+
          ∑ y∈t, pCone v (pe s (t.erase y)))) := by abel
        _ = _ := by rw [pair_add_self,add_zero]
  exact LinearMap.congr_fun h z

/-- A concrete antipodal deleted-join chain certificate through degree n.
Cardinality convention: X_j uses j+1 vertices in the two factors. -/
def PairCertificate (K : Set (Finset V)) (n : ℕ) (X : ℕ → PairChains V) : Prop :=
  (∀ j≤n, PDeleted K (j+1) (X j)) ∧ pBd (X 0)=pe ∅ ∅ ∧
  ∀ j<n, pBd (X (j+1))=pNorm (X j)

/-- The chain `({v}, ∅)` in degree `0`, the chain `({v}, {v})` in degree `1`, and zero above. -/
def fixedZ (v : V) (j : ℕ) : PairChains V :=
  if j=0 then pe {v} ∅ else if j=1 then pe {v} {v} else 0

omit [DecidableEq V] in
theorem fixedZ_good (K : Set (Finset V)) (v : V)
    (hv : {v}∈K) (he : (∅ : Finset V)∈K) (j : ℕ) :
    PGood K (j+1) (fixedZ v j) := by
  unfold fixedZ
  by_cases hj : j=0
  · subst j
    simp only [ite_true]
    exact psupp_e ⟨hv,he,by simp⟩
  · by_cases h1 : j=1
    · subst j
      simp only [ite_eq_right (show (1 : ℕ)≠0 by decide),ite_true]
      exact psupp_e ⟨hv,hv,by simp⟩
    · simp only [ite_eq_right hj,ite_eq_right h1]
      exact psupp_zero _

theorem fixedZ_bd0 (v : V) : pBd (fixedZ v 0)=pe ∅ ∅ := by
  simp [fixedZ,pBd_e]

theorem fixedZ_bd (v : V) (j : ℕ) : pBd (fixedZ v (j+1))=pNorm (fixedZ v j) := by
  cases j with
  | zero => simp [fixedZ,pBd_e,pNorm_e,add_comm]
  | succ j =>
    cases j with
    | zero => simp [fixedZ,pNorm_e,pair_add_self]
    | succ j => simp [fixedZ]

/-- The comparison chains of a pair certificate on a cone with apex `v`. -/
def comparisonY (v : V) (X : ℕ→PairChains V) : ℕ→PairChains V
  | 0 => 0
  | j+1 => pCone v (X j+fixedZ v j+pNorm (comparisonY v X j))

theorem comparisonY_good (K : Set (Finset V)) (v : V)
    (hv : {v}∈K) (he : (∅ : Finset V)∈K)
    (hcone : ∀ s∈K, insert v s∈K) (n : ℕ) (X : ℕ→PairChains V)
    (hX : PairCertificate K n X) :
    ∀ j≤n+1, PGood K (j+1) (comparisonY v X j) := by
  intro j
  induction j with
  | zero =>
    intro hj
    exact psupp_zero _
  | succ j ih =>
    intro hj
    rw [comparisonY]
    have hgood : PGood K (j+1) (X j+fixedZ v j+pNorm (comparisonY v X j)) :=
      psupp_add (psupp_add (pdeleted_good (hX.1 j (by omega))) (fixedZ_good K v hv he j))
        (pgood_norm (ih (by omega)))
    exact pCone_good K v hcone hgood

theorem comparisonY_bd (K : Set (Finset V)) (v : V) (n : ℕ)
    (X : ℕ → PairChains V) (hX : PairCertificate K n X) :
    ∀ j≤n, pBd (comparisonY v X (j+1))=X j+fixedZ v j+pNorm (comparisonY v X j) := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [comparisonY]
    let y := X 0+fixedZ v 0+pNorm (comparisonY v X 0)
    have hδ : pBd y=0 := by
      simp [y,map_add,hX.2.1,fixedZ_bd0,comparisonY,pair_add_self]
    have hc := pCone_contract v y
    rwa [hδ,map_zero,add_zero] at hc
  | succ j ih =>
    intro hj
    rw [comparisonY]
    let y := X (j+1)+fixedZ v (j+1)+pNorm (comparisonY v X (j+1))
    have hδ : pBd y=0 := by
      unfold y
      rw [map_add,map_add,hX.2.2 j (by omega),fixedZ_bd,pBd_norm,ih (by omega),
        map_add,map_add,pNorm_norm,add_zero,pair_add_self]
    have hc := pCone_contract v y
    rwa [hδ,map_zero,add_zero] at hc

theorem norm_degree_zero_pair (K : Set (Finset V)) (f : Cochain V)
    (hf : RelativeOn K f) {z : PairChains V} (hz : PGood K 2 z) :
    pEval (norm f) z=0 := by
  rw [← show pEval (0 : Cochain V) z=0 by rw [pEval_zero]; rfl]
  apply pEval_congr
  intro p hp
  have h := hz p hp
  by_cases hd : Disjoint p.1 p.2
  · simp [norm,hf _ h.1 _ h.2.1 hd,hf _ h.2.1 _ h.1 hd.symm]
  · have hinter : (p.1∩p.2).Nonempty := by rwa [← not_disjoint_iff_nonempty_inter]
    obtain ⟨v,hv⟩ := hinter
    have hm := mem_inter.mp hv
    have hc1 : p.1.card=1 := by
      have h₁ := card_pos.mpr ⟨v,hm.1⟩
      have h₂ := card_pos.mpr ⟨v,hm.2⟩
      omega
    have hc2 : p.2.card=1 := by omega
    have h1 : p.1={v} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm.1)
      (by rw [hc1,card_singleton])).symm
    have h2 : p.2={v} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm.2)
      (by rw [hc2,card_singleton])).symm
    simp [norm,h1,h2,sum_self_zmod2]

/-- A conic source with an explicit deleted-join certificate of length
d+1 cannot pull back diagonal data with fixed-vertex evaluation one.
This is a chain-level replacement for the deleted-product Borel height
argument and works on actual (not full simplex) source faces. -/
theorem cone_certificate_obstruction (K : Set (Finset V)) (v : V)
    (hv : {v}∈K) (he : (∅ : Finset V)∈K)
    (hcone : ∀ s∈K, insert v s∈K)
    (d : ℕ) (u : ℕ→Cochain V) (hu : DiagonalData K u d)
    (X : ℕ→PairChains V) (hX : PairCertificate K (d+1) X) : False := by
  have hYgood := comparisonY_good K v hv he hcone (d+1) X hX
  have hYbd := comparisonY_bd K v (d+1) X hX
  let Y := comparisonY v X
  have hbase : pEval (u d) (pBd (Y 2))=1 := by
    change pEval (u d) (pBd (comparisonY v X (1+1)))=1
    rw [hYbd 1 (by omega),map_add,map_add,
      pEval_deleted_zero (hX.1 1 (by omega)) (hu.1 d le_rfl),
      pEval_norm,norm_degree_zero_pair K (u d) (hu.1 d le_rfl) (hYgood 1 (by omega))]
    simp [fixedZ,pEval_e,hu.2.2.2 v hv]
  have hi : ∀ j≤d, pEval (u (d-j)) (pBd (Y (j+2)))=1 := by
    intro j
    induction j with
    | zero =>
      intro hj
      simpa using hbase
    | succ j ih =>
      intro hj
      have hcard : j+2≤d+1 := by omega
      have hrel := hu.1 (d-(j+1)) (by omega)
      have hδ := hu.2.2.1 (d-(j+1)) (by omega)
      have heq : d-(j+1)+1=d-j := by omega
      rw [heq] at hδ
      have hgood := hYgood (j+2) (by omega)
      have hnorm : pEval (norm (u (d-(j+1)))) (Y (j+2)) =
          pEval (delta (u (d-j))) (Y (j+2)) :=
        (pEval_eqOnFaces hgood hδ).symm
      rw [← pEval_bd] at hnorm
      have hzero : fixedZ v (j+2)=0 := by simp [fixedZ]
      rw [show j+1+2=(j+2)+1 by omega,hYbd (j+2) hcard,map_add,map_add,hzero,map_zero,
        pEval_deleted_zero (hX.1 (j+2) hcard) hrel,zero_add,
        pEval_norm,hnorm]
      simpa using ih (by omega)
  have hlast := hi d le_rfl
  rw [Nat.sub_self,pEval_bd] at hlast
  have hzero := pEval_eqOnFaces (hYgood (d+2) (by omega)) hu.2.1
  change pEval (delta (u 0)) (Y (d+2))=pEval (0 : Cochain V) (Y (d+2)) at hzero
  rw [pEval_zero] at hzero
  exact zero_ne_one (hzero.symm.trans hlast)

section RestrictSource

variable {W : Type*} [DecidableEq W]

/-- A linear map of chains commuting with the boundary on the faces of `K`. -/
def ChainMapOn (a : Chains V →ₗ[F] Chains W) (K : Set (Finset V)) : Prop :=
  ∀ s∈K, chainBd (a (e s))=a (chainBd (e s))

/-- A linear map of chains sending every face of `K` to a chain supported on faces of `T`. -/
def SupportedMapOn (a : Chains V →ₗ[F] Chains W) (K : Set (Finset V))
    (T : Set (Finset W)) : Prop :=
  ∀ s∈K, ∀ t∈(a (e s)).support, t∈T

/-- A linear map of chains sending disjoint faces of `K` to chains supported on pairwise disjoint
faces. -/
def AlmostDisjointOn (a : Chains V →ₗ[F] Chains W) (K : Set (Finset V)) : Prop :=
  ∀ s∈K, ∀ t∈K, Disjoint s t → ∀ u∈(a (e s)).support,
    ∀ w∈(a (e t)).support, Disjoint u w

/-- A linear map of chains sending every vertex of `K` to an odd sum of vertices. -/
def AugmentedVerticesOn (a : Chains V →ₗ[F] Chains W) (K : Set (Finset V)) : Prop :=
  ∀ v : V, {v}∈K → (∀ t∈(a (e {v})).support,t.card=1) ∧
    (∑ t∈(a (e {v})).support,a (e {v}) t)=1

theorem delta_pullback_on {a : Chains V →ₗ[F] Chains W} {K : Set (Finset V)}
    (ha : ChainMapOn a K) (f : Cochain W) :
    EqOnFaces K (delta (pullback a f)) (pullback a (delta f)) := by
  intro s hs t ht
  change (∑ x ∈ s, linEval f (a (e (s.erase x))) (a (e t))) +
    (∑ y ∈ t, linEval f (a (e s)) (a (e (t.erase y)))) =
      linEval (delta f) (a (e s)) (a (e t))
  rw [linEval_delta,ha s hs,ha t
      ht,chainBd_e,chainBd_e,map_sum,map_sum,map_sum,map_sum,LinearMap.sum_apply]

omit [DecidableEq V] [DecidableEq W] in
theorem pullback_eq_on_restricted {a : Chains V →ₗ[F] Chains W}
    {K : Set (Finset V)} {T : Set (Finset W)}
    (hs : SupportedMapOn a K T) {f g : Cochain W} (he : EqOnFaces T f g) :
    EqOnFaces K (pullback a f) (pullback a g) := by
  intro s hs' t ht'
  unfold pullback
  rw [linEval_expand,linEval_expand]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro w hw
  rw [he u (hs s hs' u hu) w (hs t ht' w hw)]

theorem pullback_diagonal_on {a : Chains V →ₗ[F] Chains W}
    {K : Set (Finset V)} {T : Set (Finset W)}
    (ha : ChainMapOn a K) (hs : SupportedMapOn a K T)
    (hdis : AlmostDisjointOn a K) (haug : AugmentedVerticesOn a K)
    {u : ℕ→Cochain W} {d : ℕ} (h : DiagonalData T u d) :
    DiagonalData K (fun i=>pullback a (u i)) d := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi s hs' t ht' hst
    exact linEval_zero_of _ _ _ (fun p hp q hq=>
      h.1 i hi _ (hs s hs' p hp) _ (hs t ht' q hq) (hdis s hs' t ht' hst p hp q hq))
  · intro s hs' t ht'
    rw [delta_pullback_on ha _ s hs' t ht',
      pullback_eq_on_restricted hs (g:=0) h.2.1 s hs' t ht']
    exact linEval_zero_of _ _ _ (fun _ _ _ _=>rfl)
  · intro i hi s hs' t ht'
    rw [delta_pullback_on ha _ s hs' t ht',
      norm_pullback a (u i)]
    exact pullback_eq_on_restricted hs (h.2.2.1 i hi) s hs' t ht'
  · intro v hv
    exact linEval_fixed_odd (h.1 d le_rfl) h.2.2.2 _
      (fun t ht=>⟨hs _ hv t ht,(haug v hv).1 t ht⟩) (haug v hv).2

/-- Nonexistence of a map from a conic source with an explicit deleted
join certificate, into a target carrying its constructed diagonal. -/
theorem no_map_cone_certificate {a : Chains V →ₗ[F] Chains W}
    {K : Set (Finset V)} {T : Set (Finset W)}
    (ha : ChainMapOn a K) (hs : SupportedMapOn a K T)
    (hdis : AlmostDisjointOn a K) (haug : AugmentedVerticesOn a K)
    {u : ℕ→Cochain W} {d : ℕ} (h : DiagonalData T u d)
    (v : V) (hv : {v}∈K) (he : (∅ : Finset V)∈K)
    (hcone : ∀ s∈K, insert v s∈K) (X : ℕ→PairChains V)
    (hX : PairCertificate K (d+1) X) : False :=
  cone_certificate_obstruction K v hv he hcone d _ (pullback_diagonal_on ha hs hdis haug h) X hX

end RestrictSource

end Pair

end TopComb.BorelDiagonal
