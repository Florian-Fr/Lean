module

public import TopComb.FacetPaths.CombinatorialSegments

/-!
# Normal families, links and flag deficiency

Benedetti and Menara, arXiv:2611.08071, §4. A family includes its empty face. The
condition on links is expressed with a bound on the size of each deficient face.
-/

@[expose] public section

open Finset TopComb.BannerComplexes TopComb.FacetPaths

namespace TopComb.FlagDiameter

variable {ι : Type*} [DecidableEq ι] {S : Set (Finset ι)} {m k : ℕ}

/-- A normal pure family, in the conventions of `IsFlagFamily`. -/
structure Normal (S : Set (Finset ι)) (m : ℕ) : Prop where
  down : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S
  exists_facet : ∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ t.card = m
  connected : ∀ s ∈ S, s.card + 2 ≤ m → ∀ x y, x ∉ s → y ∉ s → insert x s ∈ S → insert y s ∈ S →
    Relation.ReflTransGen (fun a b => a ∉ s ∧ b ∉ s ∧ insert a (insert b s) ∈ S) x y

theorem Normal.link (hS : Normal S (m + 1)) (v : ι) :
    Normal (vertexLink S v) m where
  down := vertexLink_down hS.down v
  exists_facet s hs := by
    obtain ⟨t, ht, hst, hc⟩ := hS.exists_facet _ hs.2
    have hvt : v ∈ t := hst (mem_insert_self v s)
    refine ⟨t.erase v, ⟨notMem_erase v t, by rwa [insert_erase hvt]⟩, fun a ha => mem_erase.mpr
      ⟨fun h => hs.1 (h ▸ ha), hst (mem_insert_of_mem ha)⟩, ?_⟩
    rw [card_erase_of_mem hvt, hc, Nat.add_sub_cancel]
  connected s hs hc x y hx hy hxs hys := by
    have hxv : x ≠ v := fun h => hxs.1 (h ▸ mem_insert_self x s)
    have hyv : y ≠ v := fun h => hys.1 (h ▸ mem_insert_self y s)
    have h := hS.connected (insert v s) hs.2 (by rw [card_insert_of_notMem hs.1]; omega) x y
      (by simp [hx, hxv]) (by simp [hy, hyv]) (by rw [insert_comm]; exact hxs.2)
      (by rw [insert_comm]; exact hys.2)
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ h
    obtain ⟨ha, hb, hab⟩ := hab
    rw [mem_insert, not_or] at ha hb
    refine ⟨ha.2, hb.2, ?_, ?_⟩
    · simp [Ne.symm ha.1, Ne.symm hb.1, hs.1]
    · rwa [insert_comm v a, insert_comm v b]


theorem Normal.exists_near (hS : Normal S m) {Y : Set ι} (hm : 2 ≤ m) {X : Finset ι} (hX : X ∈ S)
    (hXm : X.card = m) (hY : ∃ y ∈ Y, {y} ∈ S) : ∃ k, ∃ x ∈ X, Near S Y k x := by
  obtain ⟨y, hy, hyS⟩ := hY
  obtain ⟨x, hx⟩ : X.Nonempty := card_pos.mp (by omega)
  have hxS : {x} ∈ S := hS.down X hX _ (singleton_subset_iff.mpr hx)
  have h := hS.connected ∅ (hS.down X hX _ (empty_subset _)) (by simpa using hm) x y
    (notMem_empty x) (notMem_empty y) (by simpa using hxS) (by simpa using hyS)
  have key : ∀ a, Relation.ReflTransGen (fun a b => a ∉ (∅ : Finset ι) ∧ b ∉ (∅ : Finset ι) ∧
      insert a (insert b (∅ : Finset ι)) ∈ S) a y → ∃ k, Near S Y k a := by
    intro a ha
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, hy⟩
    | head hab _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, hk.of_edge (by simpa using hab.2.2)⟩
  obtain ⟨k, hk⟩ := key x h
  exact ⟨k, x, hx, hk⟩

/-- Every finite clique spans a face, including the empty clique. -/
def Flag (S : Set (Finset ι)) : Prop :=
  ∀ W : Finset ι, (∀ u ∈ W, ∀ v ∈ W, {u, v} ∈ S) → W ∈ S

/-- Flagness for links of dimension at least two at faces of size at least `k`. -/
def Good (S : Set (Finset ι)) (m k : ℕ) : Prop :=
  ∀ σ ∈ S, k ≤ σ.card → σ.card + 3 ≤ m → Flag (familyLink S σ)

theorem Good.link (h : Good S (m + 1) k) (v : ι) : Good (vertexLink S v) m (k - 1) := by
  intro σ hσ h₁ h₂
  rw [familyLink_vertexLink hσ.1]
  exact h _ hσ.2 (by rw [card_insert_of_notMem hσ.1]; omega)
    (by rw [card_insert_of_notMem hσ.1]; omega)

variable {X Z U : Finset ι} {Y : Set ι} {finish : Prop}

/-- In the last block the destination is an entire facet. In intermediate blocks
only the first vertex in a target set is allowed to occur. -/
def EndAt (Y : Set ι) (finish : Prop) (Z U : Finset ι) : Prop :=
  (finish → (Z : Set ι) = Y) ∧
  (¬finish → ∃ y ∈ Z, y ∈ Y ∧ ∀ w ∈ U, w ∈ Y → w = y)

/-- A walk and a finite set of available vertices accounting for its length. -/
structure Route (S : Set (Finset ι)) (m k : ℕ) (X Z U : Finset ι) (l : ℕ) : Prop where
  walk : ∃ p : (facetPathGraph S m).Walk X Z, p.length = l
  facet : Z ∈ S
  card : Z.card = m
  left : X ⊆ U
  right : Z ⊆ U
  verts : ∀ u ∈ U, {u} ∈ S
  cost : l ≤ 2 ^ k * (U.card - m)
  small : m = 1 → U ⊆ X ∪ Z

/-- Induction statement, allowing both a target facet and a set of vertices. -/
def Routes (S : Set (Finset ι)) (m k : ℕ) : Prop :=
  ∀ (X : Finset ι) (Y : Set ι) (finish : Prop), X ∈ S → X.card = m →
    (∃ y ∈ Y, {y} ∈ S) → (finish → ∃ F ∈ S, F.card = m ∧ (F : Set ι) = Y) →
    (¬finish → ∀ x ∈ X, x ∉ Y) →
    ∃ Z U l, Route S m k X Z U l ∧ EndAt Y finish Z U

theorem Route.lift {v : ι} {l : ℕ} (hr : Route (vertexLink S v) m k X Z U l)
    (hS : Normal S (m + 1)) (hv : {v} ∈ S) (hm : 1 ≤ m) :
    Route S (m + 1) k (insert v X) (insert v Z) (insert v U) l := by
  have hvU : v ∉ U := fun h => (hr.verts v h).1 (mem_singleton_self _)
  refine ⟨?_, hr.facet.2, by rw [card_insert_of_notMem hr.facet.1, hr.card],
    insert_subset_insert v hr.left, insert_subset_insert v hr.right, ?_, ?_, by omega⟩
  · obtain ⟨p, rfl⟩ := hr.walk
    exact ⟨p.map (insertHom S m v), SimpleGraph.Walk.length_map _ _⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact hv
    · exact hS.down _ (hr.verts u hu).2 _ (subset_insert _ _)
  · rw [card_insert_of_notMem hvU, Nat.add_sub_add_right]
    exact hr.cost

end TopComb.FlagDiameter
