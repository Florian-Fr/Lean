module

public import TopologicalFLM.FaceWordOrder
public import TopologicalFLM.BitSparseEquations

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.FaceWords
open TopComb

open Sheets BinaryMatrix
variable {A : Type} [DecidableEq A]
def included (u v : List A) := u.all (fun a => decide (a ∈ v))
def same (u v : List A) := included u v && included v u
def orbitWord (s : A → A) (ls : Facets A) (u : List A) :=
  ls.map fun w => same w u || same w (u.map s)
def removed (w : List A) (v : A) := w.filter (fun x => decide (x ≠ v))
def row (s : A → A) (vs : List A) (ls : Facets A) (w : List A) : BinaryElimination.Equation (List Bool) :=
  (w.map (fun v => orbitWord s ls (removed w v)),value s vs w)
def rows (s : A → A) (vs : List A) (ls : Facets A) (d : ℕ) :=
  (ls.filter (fun w => decide (w.length = d+1))).map (row s vs ls)
def fullHeight (s : A → A) (ls : Facets A) :=
  Nat.findGreatest (fun d => !consistent (rows s ls.flatten ls d)) ls.flatten.length

theorem same_spec (u v : List A) : same u v = true ↔ u.toFinset = v.toFinset := by
  simp only [same,included,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨h,j⟩ => Finset.Subset.antisymm (by simpa [Finset.subset_iff] using h) (by simpa [Finset.subset_iff] using j),
    fun h => ⟨by simpa [Finset.subset_iff] using h.subset,by simpa [Finset.subset_iff] using h.symm.subset⟩⟩

def mask (ls : Facets A) (S : Key A) := ls.map (fun w => decide (w.toFinset ∈ S))

variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)
def Covers (ls : Facets V) := ∀ a : Finset V, a ∈ K ↔ ∃ w ∈ ls, w.toFinset = a

theorem word_eq_mask (ls : Facets V) (u : List V) :
    orbitWord t.s ls u = mask ls (key t.s u.toFinset) := by
  apply List.map_congr_left
  intro w _
  apply Bool.eq_iff_iff.mpr
  have he : (u.map t.s).toFinset = u.toFinset.image t.s := by ext x;simp
  simp [same_spec,key,he]

theorem mask_injective (ls : Facets V) (hc : Covers (K := K) ls) {a b : Finset V}
    (ha : a ∈ K) (h : mask ls (key t.s a) = mask ls (key t.s b)) : key t.s a = key t.s b := by
  obtain ⟨w,hw,hwa⟩ := (hc _).mp ha
  have e := List.map_inj_left.mp h w hw
  have hmem : a = b ∨ a = b.image t.s := by simpa [hwa,key] using e.symm
  exact (key_eq _ t.ss).mpr hmem

theorem removed_set (w : List V) (v : V) : (removed w v).toFinset = w.toFinset.erase v := by
  ext x;simp [removed,and_comm]

variable (ls : Facets V) (hc : Covers (K := K) ls) (hs : ∀ w ∈ ls, w.Nodup)
variable (vs : List V) (contains : ∀ v, v ∈ vs) (order : StrictMono (fun x : V => vs.idxOf x))
include contains order in
theorem row_iff (g : List Bool → Bool) (f : Key V → Bool)
    (agree : ∀ a ∈ K, g (mask ls (key t.s a)) = f (key t.s a))
    (w : List V) (ha : w.toFinset ∈ K) (hn : w.Nodup) (hl : 2 ≤ w.length) :
    ((row t.s vs ls w).1.map g).foldl xor false = (row t.s vs ls w).2 ↔
      Satisfies f (equation t.s w.toFinset) := by
  have e (v : V) (hv : v ∈ w) : g (orbitWord t.s ls (removed w v)) = f (key t.s (w.toFinset.erase v)) := by
    rw [word_eq_mask,removed_set]
    apply agree
    apply K.isRelLowerSet_faces.mem_of_le ha (Finset.erase_subset ..)
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hv),List.toFinset_card_of_nodup hn];omega
  have hp : w.Perm (w.toFinset.sort (· ≤ ·)) := (List.perm_ext_iff_of_nodup hn (Finset.sort_nodup ..)).mpr (by simp)
  let : Std.Commutative xor := ⟨by decide⟩
  let : Std.Associative xor := ⟨by decide⟩
  have j := (hp.map (fun v => f (key t.s (w.toFinset.erase v)))).foldl_op_eq (op := xor) (a := false)
  simp only [row,Satisfies,equation,List.map_map,Function.comp_def,value_changes t vs contains order w ha hn]
  rw [List.map_congr_left e,j]

include hc hs contains order in
theorem rows_exact (d : ℕ) (hd : 0 < d) :
    consistent (rows t.s vs ls d) = true ↔ Exact t.s K d := by
  rw [consistent_correct]
  simp only [rows,List.forall_mem_map,List.mem_filter,decide_eq_true_eq,and_imp]
  constructor
  · rintro ⟨g,hg⟩
    let f := fun S => g (mask ls S)
    refine ⟨f,fun a ha hcard => ?_⟩
    obtain ⟨w,hw,rfl⟩ := (hc _).mp ha
    have hn := hs w hw
    rw [List.toFinset_card_of_nodup hn] at hcard
    exact (row_iff t ls vs contains order g f (fun _ _ => rfl) w ha hn (by omega)).mp (hg w hw hcard)
  rintro ⟨f,hf⟩
  classical
  let g (b : List Bool) := if h : ∃ a ∈ K, mask ls (key t.s a) = b then f (key t.s h.choose) else false
  have agree (a : Finset V) (ha : a ∈ K) : g (mask ls (key t.s a)) = f (key t.s a) := by
    have h : ∃ b ∈ K, mask ls (key t.s b) = mask ls (key t.s a) := ⟨a,ha,rfl⟩
    unfold g
    rw [dite_eq_left h,mask_injective t ls hc h.choose_spec.1 h.choose_spec.2]
  refine ⟨g,fun w hw hl => ?_⟩
  have ha := (hc _).mpr ⟨w,hw,rfl⟩
  have hn := hs w hw
  exact (row_iff t ls vs contains order g f agree w ha hn (by omega)).mpr
    (hf _ ha (by simpa [List.toFinset_card_of_nodup hn] using hl))

end TopologicalFLM.Algorithms.TapeMachine.FaceWords
