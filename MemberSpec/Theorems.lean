/-
解決規則・特権ロール集合の性質定理、および 4 不変条件チェッカーの健全性定理。
-/
import MemberSpec.Invariants

namespace MemberSpec

/-! ## 基本補題 -/

theorem foldl_or_admin_true
    (xs : List ViewPerms) (init : ViewPerms)
    (h : init.administrator = true ∨ ∃ p ∈ xs, p.administrator = true) :
    (xs.foldl ViewPerms.or init).administrator = true := by
  induction xs generalizing init with
  | nil =>
    rcases h with hinit | ⟨_, hp, _⟩
    · exact hinit
    · cases hp
  | cons x xs ih =>
    apply ih
    rcases h with hinit | ⟨p, hp, hpa⟩
    · left
      simp [ViewPerms.or, hinit]
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hmem
      · left
        simp [ViewPerms.or, hpa]
      · right
        exact ⟨p, hmem, hpa⟩

theorem find?_channel_eq {s : Snapshot} {cid : ChannelId} {c : Channel}
    (h : s.findChannel? cid = some c) : c ∈ s.channels ∧ c.id = cid := by
  unfold Snapshot.findChannel? at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have hp := List.find?_some h
  simpa using hp

theorem find?_role_eq {s : Snapshot} {rid : RoleId} {r : Role}
    (h : s.findRole? rid = some r) : r ∈ s.roles ∧ r.id = rid := by
  unfold Snapshot.findRole? at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have hp := List.find?_some h
  simpa using hp

/-! ## 構造・仕様定理 -/

/-- `ViewPerms.ofNat` と `ViewPerms.toNat` は往復一致する -/
theorem ViewPerms.ofNat_toNat (p : ViewPerms) :
    ViewPerms.ofNat (ViewPerms.toNat p) = p := by
  cases p with
  | mk a b => cases a <;> cases b <;> decide

/-- `ADMINISTRATOR` ビット保持ロールを持つメンバーは、上書きの内容にかかわらず任意のチャンネルを閲覧できる -/
theorem admin_bit_implies_can_view
    (s : Snapshot) (c : Channel) (m : Member)
    (h : memberHasAdminBit s m = true) :
    memberCanViewChannel s c m = true := by
  unfold memberHasAdminBit at h
  unfold memberCanViewChannel resolveViewFromParts
  have hBase :
      (List.foldl ViewPerms.or (roleViewPerms s s.everyoneRoleId) (m.roleIds.map (roleViewPerms s))).administrator = true := by
    apply foldl_or_admin_true
    simp only [Bool.or_eq_true, List.any_eq_true] at h
    rcases h with hEv | ⟨rid, hrid, hAdm⟩
    · left; exact hEv
    · right
      exact ⟨roleViewPerms s rid, List.mem_map_of_mem hrid, hAdm⟩
  simp [hBase]

/-- コンソール系チャンネルが 1 つ以上存在し、両不変条件が成立するなら、
`ADMINISTRATOR` 許可メンバー集合はコンソール閲覧許可メンバー集合の部分集合である。 -/
theorem admin_bit_subset_console_capable
    (s : Snapshot) (p : Policy)
    (hCon : ConsoleCapableMembersExactProp s p)
    (hAdm : AdminBitMembersExactProp s p)
    (cid : ChannelId) (hcid : cid ∈ p.consoleChannelIds) :
    ∀ uid ∈ p.allowedAdminBitMemberIds, uid ∈ p.allowedConsoleMemberIds := by
  intro uid huid
  obtain ⟨c, hcMem, hcId⟩ := hCon.1 cid hcid
  obtain ⟨m, hmMem, hmId, hmAdm⟩ := hAdm.2 uid huid
  have hView : memberCanViewChannel s c m = true := admin_bit_implies_can_view s c m hmAdm
  have hCap : memberIsConsoleCapable s p m = true := by
    unfold memberIsConsoleCapable
    rw [List.any_eq_true]
    refine ⟨cid, hcid, ?_⟩
    cases hfc : s.findChannel? cid with
    | none =>
      unfold Snapshot.findChannel? at hfc
      rw [List.find?_eq_none] at hfc
      have := hfc c hcMem
      simp [hcId] at this
    | some c' =>
      obtain ⟨_, hcid'⟩ := find?_channel_eq hfc
      -- `findChannel?` が返すチャンネルについても ADMINISTRATOR により閲覧可
      exact admin_bit_implies_can_view s c' m hmAdm
  have hIn := hCon.2.1 m hmMem hCap
  rw [hmId] at hIn
  exact hIn

/-- `privilegedRoleIds` は `ADMINISTRATOR` ビット保持ロールと統括指定ロールの和集合と一致する -/
theorem privileged_role_mem_iff (s : Snapshot) (p : Policy) (rid : RoleId) :
    rid ∈ privilegedRoleIds s p ↔
      (∃ r ∈ s.roles, r.id = rid ∧ r.permissions.testBit bitAdministrator = true) ∨
      rid ∈ p.designatedPrivilegedRoleIds := by
  unfold privilegedRoleIds adminBitRoleIds
  rw [List.mem_eraseDups, List.mem_append, List.mem_filterMap]
  constructor
  · rintro (⟨r, hr, hif⟩ | hdes)
    · left
      by_cases hbit : r.permissions.testBit bitAdministrator = true
      · simp [hbit] at hif
        exact ⟨r, hr, hif, hbit⟩
      · simp [hbit] at hif
    · right; exact hdes
  · rintro (⟨r, hr, hid, hbit⟩ | hdes)
    · left
      exact ⟨r, hr, by simp [hbit, hid]⟩
    · right; exact hdes

/-- `RoleSpec` の前提 `NoAdminHeld` との接続:
`AdminBitMembersExactProp` の下では、許可集合外のメンバーはいかなる `ADMINISTRATOR` ビット保持ロールも持たない。 -/
theorem no_admin_held_of_not_in_allowed
    (s : Snapshot) (p : Policy)
    (hAdm : AdminBitMembersExactProp s p)
    (m : Member) (hm : m ∈ s.members)
    (hNot : m.userId ∉ p.allowedAdminBitMemberIds) :
    roleHasAdmin s s.everyoneRoleId = false ∧ ∀ rid ∈ m.roleIds, roleHasAdmin s rid = false := by
  have hFalse : memberHasAdminBit s m = false := by
    cases hb : memberHasAdminBit s m with
    | false => rfl
    | true => exact absurd (hAdm.1 m hm hb) hNot
  unfold memberHasAdminBit at hFalse
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hFalse
  refine ⟨hFalse.1, ?_⟩
  intro rid hrid
  have hne := hFalse.2 rid hrid
  cases hr : roleHasAdmin s rid <;> simp [hr] at hne ⊢

/-- `BotRoleStrictlyBotsProp` の下では、人間メンバー（`isBot = false`）は BOT ロールを保持しない -/
theorem bot_role_excludes_humans
    (s : Snapshot) (p : Policy)
    (hBot : BotRoleStrictlyBotsProp s p)
    (m : Member) (hm : m ∈ s.members) (hHuman : m.isBot = false) :
    ∀ rid ∈ p.botRoleIds, rid ∉ m.roleIds := by
  intro rid hrid hmem
  have hIsBot := hBot m hm rid hrid hmem
  rw [hHuman] at hIsBot
  exact Bool.noConfusion hIsBot

/-! ## 不変条件チェッカーの健全性定理 -/

theorem checkConsoleCapableExact_sound (s : Snapshot) (p : Policy)
    (h : checkConsoleCapableExact s p = true) : ConsoleCapableMembersExactProp s p := by
  unfold checkConsoleCapableExact at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
             List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hCh, hExtra⟩, hMissing⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro cid hcid
    have hc := hCh cid hcid
    cases hfc : s.findChannel? cid with
    | none => simp [hfc] at hc
    | some c =>
      obtain ⟨hmem, hid⟩ := find?_channel_eq hfc
      exact ⟨c, hmem, hid⟩
  · intro m hm hcap
    have hx := hExtra m hm
    rcases hx with hfalse | hmem
    · rw [hcap] at hfalse; exact Bool.noConfusion hfalse
    · exact hmem
  · intro uid huid
    obtain ⟨m, hm, hid, hcap⟩ := hMissing uid huid
    exact ⟨m, hm, hid, hcap⟩

theorem checkAdminBitExact_sound (s : Snapshot) (p : Policy)
    (h : checkAdminBitExact s p = true) : AdminBitMembersExactProp s p := by
  unfold checkAdminBitExact at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
             List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨hExtra, hMissing⟩ := h
  refine ⟨?_, ?_⟩
  · intro m hm hadm
    have hx := hExtra m hm
    rcases hx with hfalse | hmem
    · rw [hadm] at hfalse; exact Bool.noConfusion hfalse
    · exact hmem
  · intro uid huid
    obtain ⟨m, hm, hid, hadm⟩ := hMissing uid huid
    exact ⟨m, hm, hid, hadm⟩

theorem checkNoDisposedRegrant_sound (s : Snapshot) (p : Policy)
    (h : checkNoDisposedRegrant s p = true) : NoDisposedMemberRegrantProp s p := by
  unfold checkNoDisposedRegrant at h
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
             ne_eq, List.contains_eq_mem, decide_eq_false_iff_not] at h
  intro dg hdg m hm hEq
  have hx := h dg hdg m hm
  rcases hx with hne | hnot
  · exact absurd hEq hne
  · exact hnot

theorem checkBotRoleStrictlyBots_sound (s : Snapshot) (p : Policy)
    (h : checkBotRoleStrictlyBots s p = true) : BotRoleStrictlyBotsProp s p := by
  unfold checkBotRoleStrictlyBots at h
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
             List.contains_eq_mem, decide_eq_false_iff_not] at h
  intro m hm rid hrid hmem
  have hx := h m hm rid hrid
  rcases hx with hnot | hbot
  · exact absurd hmem hnot
  · exact hbot

theorem checkAll_sound (s : Snapshot) (p : Policy)
    (h : checkAll s p = true) : AllInvariantsProp s p := by
  unfold checkAll at h
  simp only [Bool.and_eq_true] at h
  exact ⟨checkConsoleCapableExact_sound s p h.1.1.1,
         checkAdminBitExact_sound s p h.1.1.2,
         checkNoDisposedRegrant_sound s p h.1.2,
         checkBotRoleStrictlyBots_sound s p h.2⟩

end MemberSpec
