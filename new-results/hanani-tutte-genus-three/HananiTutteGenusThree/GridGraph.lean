import HananiTutteGenusThree.RibbonRealization
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace HananiTutteGenusThree.Grid

open HananiTutteGenusThree.Ribbon

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

abbrev Coord := Fin 1001 × Fin 1001
abbrev Cell := Fin 1000 × Fin 1000
abbrev KVertex := Coord ⊕ Fin 3
abbrev HAll := Fin 1000 × Fin 1001
def Removed (p : HAll) : Prop :=
  (p.1.val=100 ∨ p.1.val=899) ∧ 480≤p.2.val ∧ p.2.val≤487
instance (p : HAll) : Decidable (Removed p) := by unfold Removed; infer_instance
abbrev HEdge := {p : HAll // ¬ Removed p}
abbrev VEdge := Fin 1001 × Fin 1000
abbrev KEdge := HEdge ⊕ VEdge ⊕ Fin 12
abbrev Dart := KEdge × Bool

def low (x : Fin 1000) : Fin 1001 := ⟨x.val,by omega⟩
def high (x : Fin 1000) : Fin 1001 := ⟨x.val+1,by omega⟩

def centerOf (s : Fin 12) : Fin 3 := ⟨s.val/4,by omega⟩

/-- Ports of a_i,b_i,c_i,d_i in the exact order of the manuscript. -/
def port (s : Fin 12) : Coord :=
  let i := s.val/4
  let k := s.val%4
  (⟨if k<2 then 101 else 899,by split_ifs <;> omega⟩,
   ⟨if k=0 then 486-i else if k=1 then 483-i else if k=2 then 481+i else 484+i,
      by split_ifs <;> omega⟩)

def ends : KEdge → KVertex × KVertex
  | .inl p => (.inl (low p.val.1,p.val.2),.inl (high p.val.1,p.val.2))
  | .inr (.inl p) => (.inl (p.1,low p.2),.inl (p.1,high p.2))
  | .inr (.inr s) => (.inr (centerOf s),.inl (port s))

def tail (d : Dart) : KVertex := if d.2 then (ends d.1).2 else (ends d.1).1

def rev (d : Dart) : Dart := (d.1,!d.2)

def head (d : Dart) : KVertex := tail (rev d)

@[simp] theorem rev_rev (d : Dart) : rev (rev d)=d := by cases d; simp [rev]
@[simp] theorem head_rev (d : Dart) : head (rev d)=tail d := by simp [head]

theorem tail_ne_head (d : Dart) : tail d≠head d := by
  rcases d with ⟨e,s⟩
  rcases e with e|e|e <;> cases s <;>
    simp [tail,head,rev,ends,low,high,Fin.ext_iff]

/-- The port labels are distinct. -/
theorem port_injective : Function.Injective port := by decide

/-- Distinct ports at the same center are separated in at least one coordinate by ≥3. -/
theorem same_center_ports_far (s t : Fin 12) (h : centerOf s=centerOf t) (hne:s≠t) :
    (port s).1.val+2 < (port t).1.val ∨ (port t).1.val+2 < (port s).1.val ∨
    (port s).2.val+2 < (port t).2.val ∨ (port t).2.val+2 < (port s).2.val := by
  have hh : ∀ s t : Fin 12, centerOf s=centerOf t → s≠t →
      (port s).1.val+2 < (port t).1.val ∨ (port t).1.val+2 < (port s).1.val ∨
      (port s).2.val+2 < (port t).2.val ∨ (port t).2.val+2 < (port s).2.val := by decide
  exact hh s t h hne

def Adj (a b : KVertex) : Prop := ∃ d : Dart, tail d=a ∧ head d=b

theorem adj_symm {a b : KVertex} (h : Adj a b) : Adj b a := by
  obtain ⟨d,ha,hb⟩ := h
  exact ⟨rev d,hb,by simpa only [head_rev] using ha⟩

theorem adj_ne {a b : KVertex} (h : Adj a b) : a≠b := by
  obtain ⟨d,ha,hb⟩ := h
  rw [←ha,←hb]
  exact tail_ne_head d

/-- Cardinal/vertical unit step between grid points, ignoring removed rungs. -/
def GridStep (p q : Coord) : Prop :=
  (p.2=q.2 ∧ (p.1.val+1=q.1.val ∨ q.1.val+1=p.1.val)) ∨
  (p.1=q.1 ∧ (p.2.val+1=q.2.val ∨ q.2.val+1=p.2.val))

theorem adj_gridStep {p q : Coord} (h : Adj (.inl p) (.inl q)) : GridStep p q := by
  obtain ⟨⟨e,s⟩,ha,hb⟩ := h
  rcases e with e|e|e <;> cases s <;>
    simp [tail,head,rev,ends] at ha hb
  · subst p; subst q
    simp [GridStep,low,high]
  · subst p; subst q
    simp [GridStep,low,high]
  · subst p; subst q
    simp [GridStep,low,high]
  · subst p; subst q
    simp [GridStep,low,high]

theorem adj_center_port {i : Fin 3} {p : Coord} (h : Adj (.inr i) (.inl p)) :
    ∃ s : Fin 12, centerOf s=i ∧ port s=p := by
  obtain ⟨⟨e,s⟩,ha,hb⟩ := h
  rcases e with e|e|e <;> cases s <;> simp [tail,head,rev,ends] at ha hb
  exact ⟨e,ha,hb⟩

theorem no_adj_center {i j : Fin 3} : ¬ Adj (.inr i) (.inr j) := by
  rintro ⟨⟨e,s⟩,ha,hb⟩
  rcases e with e|e|e <;> cases s <;> simp [tail,head,rev,ends] at ha hb

theorem gridStep_bounds {p q : Coord} (h : GridStep p q) :
    p.1.val≤q.1.val+1 ∧ q.1.val≤p.1.val+1 ∧ p.2.val≤q.2.val+1 ∧ q.2.val≤p.2.val+1 := by
  rcases h with ⟨h1,h2|h2⟩|⟨h1,h2|h2⟩ <;> simp only [Fin.ext_iff] at h1 <;> omega

theorem gridStep_parity {p q : Coord} (h : GridStep p q) :
    (p.1.val+p.2.val)%2 ≠ (q.1.val+q.2.val)%2 := by
  rcases h with ⟨h1,h2|h2⟩|⟨h1,h2|h2⟩ <;> simp only [Fin.ext_iff] at h1 <;> omega

/-- A simple triangle cannot contain a center because its two ports are far apart. -/
theorem no_triangle_at_center (i : Fin 3) (b c : KVertex)
    (hab : Adj (.inr i) b) (hbc : Adj b c) (hca : Adj c (.inr i)) : False := by
  rcases b with b|b
  · rcases c with c|c
    · obtain ⟨s,hs,hb⟩ := adj_center_port hab
      obtain ⟨t,ht,hc⟩ := adj_center_port (adj_symm hca)
      have hne : s≠t := by
        intro he
        subst t
        exact (adj_ne hbc) (by rw [←hb,←hc])
      have hfar := same_center_ports_far s t (hs.trans ht.symm) hne
      have hstep := gridStep_bounds (adj_gridStep hbc)
      rw [hb,hc] at hfar
      omega
    · exact no_adj_center hca
  · exact no_adj_center hab

/-- The full grid-with-stars graph is triangle-free. -/
theorem triangle_free (a b c : KVertex) (hab:Adj a b) (hbc:Adj b c) (hca:Adj c a) : False := by
  rcases a with a|a
  · rcases b with b|b
    · rcases c with c|c
      · have h1 := gridStep_parity (adj_gridStep hab)
        have h2 := gridStep_parity (adj_gridStep hbc)
        have h3 := gridStep_parity (adj_gridStep hca)
        omega
      · exact no_triangle_at_center c (.inl a) (.inl b) hca hab hbc
    · exact no_triangle_at_center b c (.inl a) hbc hca hab
  · exact no_triangle_at_center a b c hab hbc hca

/-- If a simple four-cycle contains a center, its two neighbor ports would be within
two grid steps or would both be attached to a second different center, impossible. -/
theorem no_four_at_center (i : Fin 3) (b c d : KVertex) (hac : (.inr i : KVertex)≠c) (hbd : b≠d)
    (hab : Adj (.inr i) b) (hbc : Adj b c) (hcd : Adj c d) (hda : Adj d (.inr i)) : False := by
  rcases b with b|b
  · rcases d with d|d
    · obtain ⟨s,hs,hb⟩ := adj_center_port hab
      obtain ⟨t,ht,hd⟩ := adj_center_port (adj_symm hda)
      have hne : s≠t := by
        intro he
        subst t
        exact hbd (by rw [←hb,←hd])
      rcases c with c|c
      · have hfar := same_center_ports_far s t (hs.trans ht.symm) hne
        have hstep1 := gridStep_bounds (adj_gridStep hbc)
        have hstep2 := gridStep_bounds (adj_gridStep hcd)
        rw [hb,hd] at hfar
        omega
      · obtain ⟨u,hu,hb'⟩ := adj_center_port (adj_symm hbc)
        have he : s=u := port_injective (hb.trans hb'.symm)
        subst u
        exact hac (congrArg Sum.inr (hs.symm.trans hu))
    · exact no_adj_center hda
  · exact no_adj_center hab

theorem four_cycle_grid (a b c d : KVertex) (hac:a≠c) (hbd:b≠d)
    (hab:Adj a b) (hbc:Adj b c) (hcd:Adj c d) (hda:Adj d a) :
    ∃ p q r s : Coord, a=.inl p ∧ b=.inl q ∧ c=.inl r ∧ d=.inl s := by
  rcases a with a|a
  · rcases b with b|b
    · rcases c with c|c
      · rcases d with d|d
        · exact ⟨a,b,c,d,rfl,rfl,rfl,rfl⟩
        · exact False.elim (no_four_at_center d (.inl a) (.inl b) (.inl c)
            hbd.symm hac hda hab hbc hcd)
      · exact False.elim (no_four_at_center c d (.inl a) (.inl b)
          hac.symm hbd.symm hcd hda hab hbc)
    · exact False.elim (no_four_at_center b c d (.inl a)
        hbd hac.symm hbc hcd hda hab)
  · exact False.elim (no_four_at_center a b c d hac hbd hab hbc hcd hda)

/-- No parallel edges in the explicit graph: the ordered endpoint pair determines its dart. -/
theorem dart_endpoints_injective :
    Function.Injective (fun d : Dart => (tail d,head d)) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨h1,h2⟩ := h
  rcases a with a|a|a <;> rcases b with b|b|b <;> cases s <;> cases t <;>
    simp [tail,head,rev,ends,low,high,Fin.ext_iff] at h1 h2 ⊢ <;> try omega
  · exact Subtype.ext (Prod.ext (Fin.ext h1.1) (Fin.ext h1.2))
  · exact Subtype.ext (Prod.ext (Fin.ext h1.1) (Fin.ext h1.2))
  · exact Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)
  · exact Prod.ext (Fin.ext h1.1) (Fin.ext h1.2)
  · exact congrArg Fin.val (port_injective h2)
  · exact congrArg Fin.val (port_injective h1)



end HananiTutteGenusThree.Grid
