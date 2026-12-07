module

public import TopologicalFLM.ClassicalGroups

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

abbrev EvenMod (B : Type) [TopologicalSpace B] (j : ℕ) := Class B (ZMod 2) (2*j)

def parity {A : Type*} [Zero A] (t : ℕ) (a : A) := if t%2=1 then a else 0
/-- The complete Wu polynomial for Sq^{2i} c_j with target index k=j+i.
Only the range i<j is used. The leading c_k is separated from the
products (Borel–Serre §12). -/
def wuTerm {B : Type} [TopologicalSpace B] (c : ∀ j,EvenMod B j) (j k h : ℕ) : ↥(EvenMod B k) :=
  if e : h ≤ k then parity ((j-h-1).choose (k-j-h))
    (cup (multiplication (ZMod 2)) (show 2*h+2*(k-h)=2*k by omega) (c h) (c (k-h))) else 0

def wuPolynomial {B : Type} [TopologicalSpace B] (c : ∀ j,EvenMod B j) (j k : ℕ) : ↥(EvenMod B k) :=
  parity ((j-1).choose (k-j)) (c k) + ∑ h ∈ Finset.Icc 1 (k-j),wuTerm c j k h

/-- Data from the universal Chern classes on BG and ordinary cohomology
suspension to G. No assertion about squares of generators of G is assumed. -/
structure SuspensionData (X : Type) [TopologicalSpace X] (n : ℕ) where
  B : Type
  [top : TopologicalSpace B]
  c (j : ℕ) : EvenMod B j
  σ (j : ℕ) : EvenMod B j →+ Odd X j
  generators (j) : 2 ≤ j → j ≤ n → σ j (c j) ≠ 0
  S (j k : ℕ) : EvenMod B j → EvenMod B k
  sq (j k : ℕ) (Y : Type) [TopologicalSpace Y] : Odd Y j → Odd Y k
  nat (j k : ℕ) (A T : Type) [TopologicalSpace A] [TopologicalSpace T] (f : C(A,T)) (z : Odd T j) :
    pull f _ _ (sq j k T z) = sq j k A (pull f _ _ z)
  commutes (j k) (hj : 0 < j) (h : j ≤ k) (x : EvenMod B j) : sq j k X (σ j x) = σ k (S j k x)
  kills (a b k : ℕ) (ha : 0 < a) (hb : 0 < b) (e : 2*a+2*b=2*k) (x : EvenMod B a) (y : EvenMod B b) :
    σ k (cup (multiplication (ZMod 2)) e x y) = 0
  wu (j k) : 2 ≤ j → j ≤ k → k ≤ n → k-j ≤ j-1 → S j k (c j) = wuPolynomial c j k
attribute [instance] SuspensionData.top

variable {n : ℕ} (s : SuspensionData X n)
theorem SuspensionData.killTerm {j k h} (hh : 0 < h) (hk : h < k) : s.σ k (wuTerm s.c j k h) = 0 := by
  unfold wuTerm parity
  rw [dite_eq_left hk.le]
  split_ifs
  · exact s.kills h (k-h) k hh (by omega) _ _ _
  exact map_zero _

theorem SuspensionData.suspended {j k} (hj : 2 ≤ j) (h : j ≤ k) (hkn : k ≤ n) (hi : k-j ≤ j-1) :
    s.sq j k X (s.σ j (s.c j)) = parity ((j-1).choose (k-j)) (s.σ k (s.c k)) := by
  rw [s.commutes j k (by omega) h,s.wu _ _ hj h hkn hi,wuPolynomial,map_add,map_sum]
  have hz : ∑ l ∈ Finset.Icc 1 (k-j),s.σ k (wuTerm s.c j k l) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl;have := Finset.mem_Icc.mp hl
    exact s.killTerm (by omega) (by omega)
  rw [hz,add_zero];unfold parity;split_ifs <;> simp

def SuspensionData.toWu : Wu X n where
  x j := s.σ j (s.c j)
  nonzero := s.generators
  op := s.sq
  natural := s.nat
  formula _ _ := s.suspended

/-- Restrict the unitary generators to the special unitary group. -/
def suInclusion (n : ℕ) : C(SU n,Unitary n) :=
  ⟨fun x => ⟨x.val,x.property.1⟩,continuous_subtype_val.subtype_mk _⟩
theorem pull_wu {n} (t : Wu X n) (g : C(Y,X))
    (h : ∀ j,2 ≤ j → j ≤ n → pull g _ _ (t.x j) ≠ 0) : Nonempty (Wu Y n) := by
  refine ⟨⟨fun j => pull g _ _ (t.x j),h,t.op,t.natural,?_⟩⟩
  intro j k hj hjk hkn hkj
  rw [←t.natural,t.formula j k hj hjk hkn hkj]
  split_ifs <;> simp

theorem unitary_chern (n) (s : SuspensionData (Unitary n) n) (hn : 2 ≤ n)
    (e : HomotopyEquiv K.Realization (Unitary n)) : Estimates 3 n (Fintype.card V) :=
  (wu_detection K s.toWu hn e).2

theorem special_unitary_chern (n) (s : SuspensionData (Unitary n) n)
    (h : ∀ j,2 ≤ j → j ≤ n → pull (suInclusion n) _ _ (s.σ j (s.c j)) ≠ 0)
    (hn : 2 ≤ n) (e : HomotopyEquiv K.Realization (SU n)) : Estimates 3 n (Fintype.card V) :=
  (wu_detection K (pull_wu s.toWu (suInclusion n) h).some hn e).2
end TopologicalFLM.Geometry
