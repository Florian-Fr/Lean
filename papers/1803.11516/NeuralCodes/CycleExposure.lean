module

public import NeuralCodes.CapBoundary
public import NeuralCodes.CellBasis
public import NeuralCodes.CycleRetract
public import NeuralCodes.DiskCap
public import NeuralCodes.DiskCopy
public import NeuralCodes.JoinCap

/-!
# Representing a cycle by a tetrahedron boundary

Lift the two disks to a polygon with distinct vertex labels. Cone each disk
from its own apex and join the apices over the open path. The four triangles
over the closing edge bound a tetrahedron whose boundary represents the
original cycle, up to sign. All expansions up to this point collapse away.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain PreAbstractSimplicialComplex

private theorem fresh_apex {K : Cx} (h : Small K) (l : List ℕ) :
    ∃ x : ℕ, ({x} : Finset ℕ) ∉ K ∧ x ∉ l := by
  obtain ⟨x, hx⟩ := (h.1.toFinset.biUnion id ∪ l.toFinset).exists_notMem
  simp only [Finset.mem_union, List.mem_toFinset, not_or] at hx
  refine ⟨x, fun he => hx.1 ?_, hx.2⟩
  exact Finset.mem_biUnion.mpr ⟨{x}, h.1.mem_toFinset.mpr he, by simp⟩

private theorem proper_faces {Y : Cx} {s t a b : ℕ}
    (ha : ({s,t,a} : Finset ℕ) ∈ Y) (hb : ({s,t,b} : Finset ℕ) ∈ Y)
    (hs : ({s,a,b} : Finset ℕ) ∈ Y) (ht : ({t,a,b} : Finset ℕ) ∈ Y) :
    ∀ u ⊂ ({s,t,a,b} : Finset ℕ), u ∈ aug Y := by
  intro u hu
  obtain ⟨x, hx, hx'⟩ := Finset.exists_of_ssubset hu
  have h := Finset.subset_erase.mpr ⟨hu.1, hx'⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact aug_down Y _ (Or.inr ht) _ (h.trans (by grind))
  · exact aug_down Y _ (Or.inr hs) _ (h.trans (by grind))
  · exact aug_down Y _ (Or.inr hb) _ (h.trans (by grind))
  · exact aug_down Y _ (Or.inr ha) _ (h.trans (by grind))

/-- Realize the difference of the two disk chains by an oriented boundary. -/
theorem cap_expose {B : Cx} (h : Small B) {a b : ℕ} {p : List ℕ} {c d : Chains}
    (dc : Disk B a b p c) (dd : Disk B a b p d) (hn : (a :: p ++ [b]).Nodup)
    (hp : p ≠ []) : ∃ Y : Cx, Small Y ∧ Y.CollapsesTo B ∧ ∃ m, Exposes Y (c - d) m := by
  obtain ⟨s, hs, hsp⟩ := fresh_apex h (a :: p ++ [b])
  obtain ⟨L, hl, el, sl, pls, cl, -⟩ := disk_cap h dc hn s hs
  obtain ⟨t, ht, htp⟩ := fresh_apex hl (s :: (a :: p ++ [b]))
  have ⟨hts, htp'⟩ := not_or.mp (mt List.mem_cons.mpr htp)
  obtain ⟨M, hm, em, tm, pmt, dm, old⟩ := disk_cap hl (dd.mono el.le) hn t ht
  have hst : ({s,t} : Finset ℕ) ∉ M := by
    intro he
    rcases old _ he with ho | ⟨-, ho⟩
    · exact ht ((L.isRelLowerSet_faces ho).2 (by simp) (by simp))
    · exact hsp ((ho s (by simp)).resolve_left (Ne.symm hts))
  obtain ⟨Y, hy, ey, -, ya, yb, cy⟩ :=
    join_cap hm hn hp hst (Ne.symm hts) hsp htp' (fun x y he => em.le (pls x y he)) pmt
  have hs' : s ≠ a ∧ s ≠ b := by simp at hsp; tauto
  have ht' : t ≠ a ∧ t ≠ b := by simp at htp'; tauto
  have hab : a ≠ b := by simp at hn; tauto
  have hnd : [s,t,a,b].Nodup := by simp [Ne.symm hts, hs'.1, hs'.2, ht'.1, ht'.2, hab]
  refine ⟨Y, hy, ey.trans (em.trans el), {s,t,a,b}, ?_,
    proper_faces ya yb (ey.le (em.le sl)) (ey.le tm), ?_⟩
  · simpa using List.toFinset_card_of_nodup hnd
  let T := Finsupp.supported ℤ ℤ (faces (aug Y) 4)
  refine ⟨oriented ℤ [s,t,a,b] [s,t,a,b].toFinset, _, ?_,
    T.sub_mem (T.add_mem (supp_aug_mono ey.le dm) cy)
      (supp_aug_mono ey.le (supp_aug_mono em.le cl)), ?_⟩
  · rcases oriented_apply_toFinset_eq_or ℤ hnd with he | he <;> rw [he] <;> decide
  · have he := cap_boundary dc dd s t
    rw [oriented_eq_smul, map_smul, bd_single_one] at he
    have eq : [s,t,a,b].toFinset = ({s,t,a,b} : Finset ℕ) := by simp
    simpa only [eq] using he

/-- The retraction of the copied disks identifies the resulting class. -/
theorem expose_cycle {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V}
    {a : V} {p : List V} {z : Finset V →₀ ℤ} (hz : Fill K a a p z) (h0 : Fill K a a p 0)
    (hp : p ≠ []) (e : V ↪ ℕ) (B : Cx) (hb : Small B)
    (he : K.toPreAbstractSimplicialComplex.map e ≤ B) :
    ∃ Y : Cx, Small Y ∧ Y.CollapsesTo B ∧ ∃ m, Exposes Y (chainMap ℤ e z) m := by
  obtain ⟨M, f, u, v, q, c, d, hm, em, hf, hi, hn, hq, dc, dd, hc, hd⟩ :=
    copy_disks hz h0 hp e B hb he
  have hs : supp ℤ (aug M) 3 (c - d) :=
    (Finsupp.supported ℤ ℤ (faces (aug M) 3)).sub_mem dc.support dd.support
  obtain ⟨w, hw, ew⟩ := retract_cycle em hm.2 hf hi _ hs
    (by rw [map_sub, dc.boundary, dd.boundary, sub_self])
  rw [map_sub, hc, hd, sub_zero] at ew
  obtain ⟨Y, hy, ey, m, hm', hm'', r, t, hr, ht, et⟩ := cap_expose hm dc dd hn hq
  refine ⟨Y, hy, ey.trans em, m, hm', hm'', r, w + t, hr,
    (Finsupp.supported ℤ ℤ (faces (aug Y) 4)).add_mem (supp_aug_mono ey.le hw) ht, ?_⟩
  rw [et, ew, map_add, add_assoc]

end NeuralCodes.Cells
