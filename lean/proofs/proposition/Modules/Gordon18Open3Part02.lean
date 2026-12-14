import Gordon18Open3Part01

namespace GordonCertificate

theorem state18_3_149 : Checked 18 13 15 32861 66074 true :=
  checkPacked_sound 18 13 15 32861 66074 true 0x1ad609a56b4e269c4d609c63318d12846739a673107131826298c6b8ce699ac6a2252b8cc3098750946544cf2b9f1508cd4298852047520a5695e838907515a8631e28b1a2344513984f13cc26bdac731076a8ed6450d895f14298d7a8b1520cb 0 (by decide +kernel)
theorem state18_3_150 : Checked 18 13 16 65629 66586 true :=
  checkPacked_sound 18 13 16 65629 66586 true 0x18a831cc73312d29505334a22a1ac598a84b987330e53ad052b58d4b58b32ced6a44642166298b15a1255b0eb5a50e11cad2acc65a1a52b5ad8952b59d6d2a571598e6708a94b96b489ae134a88a1915b4e52ae2b394ad3ace75952d3b531645cb89d0f 0 (by decide +kernel)
theorem state18_3_151 : Checked 18 13 17 131165 67610 true :=
  checkPacked_sound 18 13 17 131165 67610 true 0x3c517be2548a2f6c59179ced11529124517b5094b5274a5af494ae3a5274c5ec139915322a408426a22e7b1b17298d73e277322e8bc4f8ba282b12c2b1cc89d25795457be295394f2b0ef7c522525a852a294322c8a9054a9af49549429f1735ed8a9e98b5f14b84e69e28629ae8b58d63a2f4b5cc731b12b2274c5ec7322a7c506 0 (by decide +kernel)
theorem state18_3_152 : Checked 18 13 1 95 73754 true :=
  checkPacked_sound 18 13 1 95 73754 true 0xa25894478bdf15c4b17458e5c5677c5623a1c77c522732258962b8ba2c7be2e61d877c542732258962c11e2f8a8e26262f61d8e3be2b709d17aa3140991509ec1322e7322b789ee5b9cf8a56e4a58a52d313b10c5462e59d6f7c5d1428452b9ea5b96f3ae2e4b9e57159189d06 0 (by decide +kernel)
theorem state18_3_153 : Checked 18 13 5 125 196634 true :=
  checkPacked_sound 18 13 5 125 196634 true 0x35ae535cb72dad5b5c7731ad721ae5adae62dcc6b1ae4b1ac7216e6396d5ad8d7298d729cc4a98d6352d531cb6a1aa6b92a6ada95356a6b98e631c85b98e531c9531cb4b94b5398d631a86354c4a98d5b52a6ad8c4a96a635c2 0 (by decide +kernel)
theorem state18_3_154 : Checked 18 14 6 93 65562 false :=
  losing_with_all_replies 18 13 6 93 65562 [2, 5, 6, 7, 8, 9, 10, 11, 13, 17] (by decide)
    ⟨state18_3_144, state18_3_145, state18_3_146, state18_3_147, state18_3_148, state18_3_149, state18_3_150, state18_3_151, state18_3_152, state18_3_153, trivial⟩
theorem state18_3_155 : Checked 18 15 2 29 65546 true :=
  winning_reply 18 14 2 29 65546 4 (by decide) state18_3_154
theorem state18_3_156 : Checked 18 16 4 25 10 false :=
  losing_with_all_replies 18 15 4 25 10 [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] (by decide)
    ⟨state18_3_12, state18_3_24, state18_3_36, state18_3_48, state18_3_60, state18_3_72, state18_3_84, state18_3_96, state18_3_108, state18_3_119, state18_3_132, state18_3_143, state18_3_155, trivial⟩
theorem state18_3_157 : Checked 18 17 3 9 8 true :=
  winning_reply 18 16 3 9 8 1 (by decide) state18_3_156

end GordonCertificate
