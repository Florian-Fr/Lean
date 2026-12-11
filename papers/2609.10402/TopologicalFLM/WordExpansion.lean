module

public import TopologicalFLM.BitTape
public import TopologicalFLM.FaceExpansion

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.TapeMachine
open TopComb

open Function
variable {V W : Type}
abbrev Job (V : Type) := List V × List V
def start (fs : Facets V) : List (Job V) := fs.map fun s => (s,[])
def extend (j : Job V) := j :: j.1.map fun v => (j.1,v::j.2)
def grow (jobs : List (Job V)) := jobs.flatMap extend
def jobs (fs : Facets V) (i : ℕ) := (grow^[i]) (start fs)
def words (fs : Facets V) (D : ℕ) := (jobs fs (D+2)).map Prod.snd
def labeled (e : V → W) (fs : Facets V) : Facets W := fs.map (List.map e)
def named (e : V → W) (p : Job V) : Job W := (p.1.map e,p.2.map e)
theorem named_jobs (e : V → W) (fs : Facets V) (i : ℕ) :
    jobs (labeled e fs) i = (jobs fs i).map (named e) := by
  unfold jobs
  induction i with
  | zero => simp [labeled,start,named,Function.comp_def]
  | succ i ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    simp [grow,List.flatMap_map,List.map_flatMap,extend,named,Function.comp_def]
theorem named_words (e : V → W) (fs : Facets V) (D : ℕ) :
    words (labeled e fs) D = labeled e (words fs D) := by
  unfold words;rw [named_jobs];simp [labeled,named,Function.comp_def]
theorem job_spec (fs : Facets V) (i : ℕ) (s w : List V) :
    (s,w) ∈ jobs fs i ↔ s ∈ fs ∧ w ⊆ s ∧ w.length ≤ i := by
  induction i generalizing s w with
  | zero => simp [jobs,start];aesop
  | succ i ih =>
    rw [jobs,iterate_succ_apply']
    change (s,w) ∈ grow (jobs fs i) ↔ _
    rw [grow,List.mem_flatMap]
    constructor
    · rintro ⟨⟨t,u⟩,hu,h⟩
      obtain ⟨ht,hsub,hlen⟩ := (ih ..).mp hu
      rcases List.mem_cons.mp h with eq|h
      · cases eq;exact ⟨ht,hsub,by omega⟩
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
      cases eq
      exact ⟨ht,List.cons_subset.mpr ⟨hv,hsub⟩,by simp;omega⟩
    rintro ⟨hs,hsub,hlen⟩
    cases w with
    | nil => exact ⟨(s,[]),(ih ..).mpr ⟨hs,by simp,by simp⟩,by simp [extend]⟩
    | cons v w =>
      obtain ⟨hv,hw⟩ := List.cons_subset.mp hsub
      exact ⟨(s,w),(ih ..).mpr ⟨hs,hw,by simpa using hlen⟩,by simp [extend,hv]⟩

def faces [DecidableEq V] (ls : Facets V) : Finset (Finset V) := (ls.map List.toFinset).toFinset.erase ∅
theorem faces_words [DecidableEq V] (fs : Facets V) (D : ℕ) : faces (words fs D) = expand fs D := by
  ext z
  simp only [faces,expand,Finset.mem_erase,List.mem_toFinset,List.mem_map,List.mem_flatMap,candidates_spec]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨⟨s,w'⟩,hs,rfl⟩ := List.mem_map.mp hw
    obtain ⟨h,sub,hl⟩ := (job_spec ..).mp hs
    exact ⟨s,h,fun x hx => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hx)),(List.toFinset_card_le _).trans hl⟩
  rintro ⟨s,hs,sub,hl⟩
  refine ⟨z.toList,List.mem_map.mpr ⟨(s,z.toList),(job_spec ..).mpr ⟨hs,?_,by simpa⟩,rfl⟩,by simp⟩
  intro x hx;exact List.mem_toFinset.mp (sub (Finset.mem_toList.mp hx))

theorem grow_length (ls : List (Job V)) (L : ℕ) (h : ∀ j ∈ ls,j.1.length ≤ L) :
    (grow ls).length ≤ ls.length*(L+1) := by
  induction ls with
  | nil => simp [grow]
  | cons j ls ih =>
    have hz := h j (by simp);have hu := ih (fun k hk => h k (by simp [hk]))
    change (extend j ++ grow ls).length ≤ (ls.length+1)*(L+1)
    rw [Nat.succ_mul,List.length_append];simp only [extend,List.length_cons,List.length_map];omega

theorem jobs_length [Wire V] (fs : Facets V) (L i : ℕ) (hL : size fs ≤ L) :
    (jobs fs i).length ≤ L*(L+1)^i := by
  induction i with
  | zero => simpa [jobs,start] using (length_le fs).trans hL
  | succ i ih =>
    rw [jobs,iterate_succ_apply',pow_succ,←Nat.mul_assoc]
    refine (grow_length (jobs fs i) L ?_).trans (Nat.mul_le_mul_right _ ih)
    rintro ⟨s,w⟩ h
    exact (length_le s).trans ((mem_le ((job_spec ..).mp h).1).trans hL)

theorem jobs_size [Wire V] (fs : Facets V) (L i : ℕ) (hL : size fs ≤ L) :
    size (jobs fs i) ≤ (L*(L+1)^i)*(2*(2*L+1+i*(2*L+1))+1) := by
  refine (list_bound _ ?_).trans (Nat.mul_le_mul_right _ (jobs_length fs L i hL))
  rintro ⟨s,w⟩ h
  obtain ⟨a,b,c⟩ := (job_spec ..).mp h
  have hs := (mem_le a).trans hL
  have hw := (list_bound w (fun x hx => (mem_le (b hx)).trans hs)).trans (Nat.mul_le_mul_right _ c)
  rw [size_pair];omega

theorem bound_input [Fintype V] [DecidableEq V] (K : AbstractSimplicialComplex V) (e : V → Label)
    (fs : Facets V) (hp : Presents K fs) : Fintype.card V ≤ size (labeled e fs) ∧ fs.length ≤ size (labeled e fs) := by
  have hc : fs.flatten.toFinset = Finset.univ := by
    ext v
    obtain ⟨_,s,hs,h⟩ := (hp _).mp (K.singleton_mem v)
    have : v ∈ s := List.mem_toFinset.mp (h (Finset.mem_singleton_self _))
    simp only [List.mem_toFinset,List.mem_flatten,Finset.mem_univ,iff_true]
    exact ⟨s,hs,this⟩
  have ht (ss : Facets V) : ss.flatten.length ≤ size (labeled e ss) := by
    induction ss with
    | nil => simp [labeled]
    | cons s ss ih =>
      have := length_le (s.map e)
      simp only [labeled,List.map_cons,size_cons,List.flatten_cons,List.length_append,List.length_map] at *;omega
  have := (List.toFinset_card_le fs.flatten).trans (ht fs)
  rw [hc,Finset.card_univ] at this
  exact ⟨this,by simpa [labeled] using length_le (labeled e fs)⟩
end TopologicalFLM.Algorithms.TapeMachine
