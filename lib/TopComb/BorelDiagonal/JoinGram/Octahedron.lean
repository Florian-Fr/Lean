module

public import TopComb.BorelDiagonal.JoinGram.Standard

/-!
# Octahedral cycles of a join of triples

For a list of disjoint triples and a choice `bs` of one non-root point in each triple, `topFace` is
the face of the block join formed by the chosen points and `octahedralCycle` is the join of the
zero-cycles `chosen point + root`, an anchored octahedral sphere. The tensor projection commutes
with adding a vertex outside the blocks, and it sends the top face to the octahedral cycle
(`TopComb.BorelDiagonal.JoinGram.joinP_octahedral`).
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.JoinGram
open Gram Pair
variable {V : Type*} [LinearOrder V]

/-- Adding the vertex `v` to every face. -/
def cInsert (v : V) : Chains V→ₗ[F] Chains V :=
 Finsupp.linearCombination F (fun s=>e (insert v s))

@[simp] theorem cInsert_e (v : V) (s : Finset V) :
 cInsert v (e s)=e (insert v s) := by simp [cInsert,e]

theorem blockP_insert_comm (A : Finset V) (hA : A.Nonempty) (x : V) (hx : x∉A)
 (s : Finset V) (hcard : (s∩A).card≤1) :
 blockP A (e (insert x s))=cInsert x (blockP A (e s)) := by
 by_cases hs : Disjoint s A
 · rw [blockP_missing A s hA hs,blockP_missing A (insert x s) hA
       (disjoint_insert_left.mpr ⟨hx,hs⟩),map_zero]
 · have he : (s∩A).Nonempty := by rwa [←not_disjoint_iff_nonempty_inter]
   obtain ⟨y,hy⟩ := he
   have hy' := mem_inter.mp hy
   have hyx : y≠x := fun h=>hx (h ▸ hy'.2)
   have he' : insert x s∩A=s∩A := by
     ext v
     simp only [mem_inter,mem_insert]
     constructor
     · rintro ⟨h|h,ha⟩
       · subst v; exact False.elim (hx ha)
       · exact ⟨h,ha⟩
     · intro h; exact ⟨Or.inr h.1,h.2⟩
   rw [blockP_present A s hA y hy hcard,blockP_present A (insert x s) hA y
       (he'.symm ▸ hy) (he'.symm ▸ hcard),map_add,cInsert_e,cInsert_e,
       erase_insert_of_ne hyx.symm,insert_comm]

theorem blockP_insert_on (L : List (Finset V)) (hp : L.Pairwise Disjoint)
 {A : Finset V} (hA : A∈L) (hAn : A.Nonempty) (v : V) (hv : v∉A)
 {n : ℕ} {z : Chains V} (hz : z∈chainGrade (blockJoin L) n) :
 blockP A (cInsert v z)=cInsert v (blockP A z) := by
 classical
 have hsum : z=∑ s∈z.support,z s • e s := by
   conv_lhs => rw [←Finsupp.sum_single z]
   unfold Finsupp.sum
   apply sum_congr rfl
   intro s hs; simp [e]
 rw [hsum,map_sum,map_sum,map_sum,map_sum]
 apply sum_congr rfl
 intro s hs
 rw [map_smul,map_smul,map_smul,map_smul,cInsert_e]
 exact congrArg (z s • ·) (blockP_insert_comm A hAn v hv s
    (face_block_card L hp hA ((chainGrade_iff _ _ _).mp hz s hs).1))

theorem joinP_insert_on_aux (L R : List (Finset V)) (hp : L.Pairwise Disjoint)
 (hsub : ∀ A∈R,A∈L) (hne : ∀ A∈L,A.Nonempty)
 (v : V) (hv : ∀ A∈R,v∉A) {n : ℕ} {z : Chains V}
 (hz : z∈chainGrade (blockJoin L) n) :
 joinP R (cInsert v z)=cInsert v (joinP R z) := by
 induction R generalizing z with
 | nil => rfl
 | cons A R ih =>
   change joinP R (blockP A (cInsert v z))=cInsert v (joinP R (blockP A z))
   rw [blockP_insert_on L hp (hsub A (by simp)) (hne A (hsub A (by simp))) v (hv A (by simp)) hz]
   exact ih (fun B hB=>hsub B (by simp [hB])) (fun B hB=>hv B (by simp [hB]))
     (by simpa using shift_map (blockP_shift (blockJoin_closed L) A (blockH_shift hp (hsub A (by
         simp)))) hz)

theorem joinP_insert_on (L : List (Finset V)) (hp : L.Pairwise Disjoint)
 (hne : ∀ A∈L,A.Nonempty) (v : V) (hv : ∀ A∈L,v∉A)
 {n : ℕ} {z : Chains V} (hz : z∈chainGrade (blockJoin L) n) :
 joinP L (cInsert v z)=cInsert v (joinP L z) :=
 joinP_insert_on_aux L L hp (fun _ h=>h) hne v hv hz

/-- The non-root point of a triple selected by a Boolean. -/
def Triple.select (A : Triple V) (b : Bool) : V := if b then A.left else A.right

theorem Triple.select_mem (A : Triple V) (b : Bool) :
 A.select b∈A.labels := by cases b <;> simp [Triple.select,Triple.labels]

theorem Triple.select_ne_root (A : Triple V) (b : Bool) :
 A.select b≠A.root := by cases b <;> simp [Triple.select,A.left_ne,A.right_ne]

/-- The face formed by the selected non-root points of a list of triples. -/
def topFace : List (Triple V)→List Bool→Finset V
 | A::L,b::bs => insert (A.select b) (topFace L bs)
 | _,_ => ∅

/-- The join of the zero-cycles `selected point + root` of a list of triples. -/
def octahedralCycle : List (Triple V)→List Bool→Chains V
 | A::L,b::bs => cInsert (A.select b) (octahedralCycle L bs)+cInsert A.root (octahedralCycle L bs)
 | _,_ => e ∅

theorem topFace_actual (L : List (Triple V)) (hp : (blocks L).Pairwise Disjoint)
 (bs : List Bool) (hlen : bs.length=L.length) :
 topFace L bs∈blockJoin (blocks L) ∧ (topFace L bs).card=L.length := by
 induction L generalizing bs with
 | nil =>
   have he : bs=[] := List.length_eq_zero_iff.mp (by simpa using hlen)
   subst bs
   exact ⟨rfl,by simp [topFace]⟩
 | cons A L ih =>
   cases bs with
   | nil => simp at hlen
   | cons b bs =>
     have hlen' : bs.length=L.length := by simpa using hlen
     obtain ⟨hs,hc⟩ := ih (List.pairwise_cons.mp hp).2 bs hlen'
     have hd := disjoint_blockCarrier A.labels (blocks L) (List.pairwise_cons.mp hp).1
     have hb : A.select b∉topFace L bs := fun h=>disjoint_left.mp hd (A.select_mem b)
          (blockJoin_carrier _ _ hs h)
     change insert (A.select b) (topFace L bs)∈blockJoin (blocks (A::L)) ∧
        (insert (A.select b) (topFace L bs)).card=(A::L).length
     exact ⟨⟨{A.select b},discrete_vertex (A.select_mem b),topFace L bs,hs,by simp⟩,
            by rw [card_insert_of_notMem hb,hc,List.length_cons]⟩

/-- The tensor projection is literally the join of the zero-cycles
(selected vertex + root), i.e. the usual anchored octahedral sphere. -/
theorem joinP_octahedral (L : List (Triple V)) (hp : (blocks L).Pairwise Disjoint)
 (bs : List Bool) (hlen : bs.length=L.length) :
 joinP (blocks L) (e (topFace L bs))=octahedralCycle L bs := by
 induction L generalizing bs with
 | nil =>
   have he : bs=[] := List.length_eq_zero_iff.mp (by simpa using hlen)
   subst bs
   rfl
 | cons A L ih =>
   cases bs with
   | nil => simp at hlen
   | cons b bs =>
     have hlen' : bs.length=L.length := by simpa using hlen
     let s := topFace L bs
     have hp' := (List.pairwise_cons.mp hp).2
     have hcard := topFace_actual L hp' bs hlen'
     have hd := disjoint_blockCarrier A.labels (blocks L) (List.pairwise_cons.mp hp).1
     have hsA : Disjoint s A.labels := (hd.mono_right (blockJoin_carrier _ _ hcard.1)).symm
     have hb : A.select b∉s := fun h=>disjoint_left.mp hsA h (A.select_mem b)
     have ha : A.labels.Nonempty := ⟨A.root,A.root_mem⟩
     have he : insert (A.select b) s∩A.labels={A.select b} := by
       ext x
       simp only [mem_inter,mem_insert,mem_singleton]
       constructor
       · rintro ⟨rfl|h,ha'⟩
         · rfl
         · exact False.elim (disjoint_left.mp hsA h ha')
       · rintro rfl; exact ⟨Or.inl rfl,A.select_mem b⟩
     have hv (v : V) (hv : v∈A.labels) : ∀ B∈blocks L,v∉B :=
       fun B hB h=>disjoint_left.mp ((List.pairwise_cons.mp hp).1 B hB) hv h
     have hne : ∀ B∈blocks L,B.Nonempty := fun B hB=>card_pos.mp (by rw [blocks_card L B hB]; omega)
     have hs := chainGrade_e _ _ s hcard.1 rfl
     change joinP (blocks L) (blockP A.labels (e (insert (A.select b) s))) =
         cInsert (A.select b) (octahedralCycle L bs)+cInsert A.root (octahedralCycle L bs)
     rw [blockP_present A.labels (insert (A.select b) s) ha (A.select b) (by rw [he]; simp)
            (by rw [he]; simp),erase_insert hb,A.root_min ha,map_add]
     rw [←cInsert_e,←cInsert_e,joinP_insert_on (blocks L) hp' hne _ (hv _ (A.select_mem b)) hs,
       joinP_insert_on (blocks L) hp' hne _ (hv _ A.root_mem) hs]
     rw [show joinP (blocks L) (e s)=octahedralCycle L bs from ih hp' bs hlen']

end TopComb.BorelDiagonal.JoinGram
