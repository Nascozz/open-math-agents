import FormalConjectures.ErdosProblems.«151»

/-! The square-root bound for clique transversals. -/

open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos151.erdos_151.variants.sqrt_bound := by
  classical
  intro n G
  suffices ∃ s : Finset (Fin n), n.sqrt ≤ #s ∧ G.IsCliqueTransversal sᶜ by
    obtain ⟨s, hs, ht⟩ := this
    calc G.cliqueTransversalNumber ≤ #sᶜ := csInf_le' ⟨sᶜ, ht, rfl⟩
      _ ≤ _ := by rw [card_compl, Fintype.card_fin]; omega
  by_cases h : ∃ v, n.sqrt ≤ #(G.neighborFinset v)
  · obtain ⟨v, hv⟩ := h
    refine ⟨_, hv, fun t ht => by_contra fun hm => ?_⟩
    simp at hm
    exact G.irrefl (hm v (ht.1.2 (by simpa using ht.1.1.insert fun w hw _ => hm w hw)
      (subset_insert v t) (mem_insert_self v t)))
  · push Not at h
    have ⟨s, hs⟩ := G.maximumIndepSet_exists
    have hc : univ ⊆ s.biUnion fun v => insert v (G.neighborFinset v) := by
      intro w _
      simp only [mem_biUnion, mem_insert, mem_neighborFinset]
      by_contra! hw
      have hi := hs.isIndepSet.insert (a := w) (by grind [adj_comm])
      have hm := (hs.isMaximalIndepSet s).2 hi (Set.subset_insert w _)
      exact (hw w (hm (Set.mem_insert w _))).1 rfl
    have : n ≤ #s * n.sqrt := by
      simpa using (card_le_card hc).trans
        (card_biUnion_le_card_mul _ _ _ fun v _ => (card_insert_le v _).trans (h v))
    refine ⟨s, by by_contra! hlt; nlinarith [Nat.sqrt_le n], fun t ht => ?_⟩
    simp
    by_contra! h
    have ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 ht.2
    exact hs.isIndepSet (h a ha) (h b hb) hab (ht.1.1 ha hb hab)
