import GSW.Realize
import GSW.W136_0
import GSW.W136_1
import GSW.W136_2
import GSW.W136_3
import GSW.W136_4
import GSW.W136_5
import GSW.W136_6
import GSW.W136_7
import GSW.W136_8
import GSW.W136_9
import GSW.W136_10
import GSW.W136_11
import GSW.W136_12
import GSW.W136_13
import GSW.W136_14
import GSW.W136_15
import GSW.W136_16
import GSW.W136_17
import GSW.W136_18
import GSW.W136_19
import GSW.W136_20
import GSW.W136_21
import GSW.W136_22
import GSW.W136_23
import GSW.W136_24
import GSW.W136_25
import GSW.W136_26
import GSW.W136_27
import GSW.W136_28
import GSW.W136_29
import GSW.W136_30
import GSW.W136_31
import GSW.W136_32
import GSW.W136_33
import GSW.W136_34
import GSW.W136_35
import GSW.W136_36
import GSW.W136_37
import GSW.W136_38
import GSW.W136_39
import GSW.W136_40
import GSW.W136_41
import GSW.W136_42
import GSW.W136_43
import GSW.W136_44
import GSW.W136_45
import GSW.W136_46
import GSW.W136_47
import GSW.W136_48
import GSW.W136_49
import GSW.W136_50
import GSW.W136_51
import GSW.W136_52
import GSW.W136_53
import GSW.W136_54
import GSW.W136_55
import GSW.W136_56
import GSW.W136_57
import GSW.W136_58
import GSW.W136_59
import GSW.W136_60
import GSW.W136_61
import GSW.W136_62
import GSW.W136_63
import GSW.W136_64
import GSW.W136_65
import GSW.W136_66
import GSW.W136_67
import GSW.W136_68
import GSW.W136_69
import GSW.W136_70
import GSW.W136_71
import GSW.W136_72
import GSW.W136_73
import GSW.W136_74
import GSW.W136_75
import GSW.W136_76
import GSW.W136_77
import GSW.W136_78
import GSW.W136_79
import GSW.W136_80
import GSW.W136_81
import GSW.W136_82
import GSW.W136_83
import GSW.W136_84
import GSW.W136_85
import GSW.W136_86
import GSW.W136_87
import GSW.W136_88
import GSW.W136_89
import GSW.W136_90
import GSW.W136_91
import GSW.W136_92
import GSW.W136_93
import GSW.W136_94
import GSW.W136_95
import GSW.W136_96
import GSW.W136_97
import GSW.W136_98
import GSW.W136_99
import GSW.W136_100
import GSW.W136_101
import GSW.W136_102
import GSW.W136_103
import GSW.W136_104
import GSW.W136_105
import GSW.W136_106
import GSW.W136_107
import GSW.W136_108
import GSW.W136_109
import GSW.W136_110
import GSW.W136_111
import GSW.W136_112
import GSW.W136_113
import GSW.W136_114
import GSW.W136_115
import GSW.W136_116
import GSW.W136_117
import GSW.W136_118
import GSW.W136_119
import GSW.W136_120
import GSW.W136_121
import GSW.W136_122
import GSW.W136_123
import GSW.W136_124
import GSW.W136_125
import GSW.W136_126
import GSW.W136_127
import GSW.W136_128
import GSW.W136_129
import GSW.W136_130
import GSW.W136_131
import GSW.W136_132
import GSW.W136_133
import GSW.W136_134
import GSW.W136_136

/-! Every weight `k = 0..136` except 135 (no GS witness found there; W(n, n-1) is cited from a skew-Hadamard matrix of order n): an explicit Goethals-Seidel witness for W(136, k). -/

namespace GSW
namespace W136_All

theorem r0 : GSRealizes 34 0 W136_0.A W136_0.B W136_0.C W136_0.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_0.weight, W136_0.pafs⟩

theorem r1 : GSRealizes 34 1 W136_1.A W136_1.B W136_1.C W136_1.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_1.weight, W136_1.pafs⟩

theorem r2 : GSRealizes 34 2 W136_2.A W136_2.B W136_2.C W136_2.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_2.weight, W136_2.pafs⟩

theorem r3 : GSRealizes 34 3 W136_3.A W136_3.B W136_3.C W136_3.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_3.weight, W136_3.pafs⟩

theorem r4 : GSRealizes 34 4 W136_4.A W136_4.B W136_4.C W136_4.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_4.weight, W136_4.pafs⟩

theorem r5 : GSRealizes 34 5 W136_5.A W136_5.B W136_5.C W136_5.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_5.weight, W136_5.pafs⟩

theorem r6 : GSRealizes 34 6 W136_6.A W136_6.B W136_6.C W136_6.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_6.weight, W136_6.pafs⟩

theorem r7 : GSRealizes 34 7 W136_7.A W136_7.B W136_7.C W136_7.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_7.weight, W136_7.pafs⟩

theorem r8 : GSRealizes 34 8 W136_8.A W136_8.B W136_8.C W136_8.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_8.weight, W136_8.pafs⟩

theorem r9 : GSRealizes 34 9 W136_9.A W136_9.B W136_9.C W136_9.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_9.weight, W136_9.pafs⟩

theorem r10 : GSRealizes 34 10 W136_10.A W136_10.B W136_10.C W136_10.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_10.weight, W136_10.pafs⟩

theorem r11 : GSRealizes 34 11 W136_11.A W136_11.B W136_11.C W136_11.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_11.weight, W136_11.pafs⟩

theorem r12 : GSRealizes 34 12 W136_12.A W136_12.B W136_12.C W136_12.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_12.weight, W136_12.pafs⟩

theorem r13 : GSRealizes 34 13 W136_13.A W136_13.B W136_13.C W136_13.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_13.weight, W136_13.pafs⟩

theorem r14 : GSRealizes 34 14 W136_14.A W136_14.B W136_14.C W136_14.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_14.weight, W136_14.pafs⟩

theorem r15 : GSRealizes 34 15 W136_15.A W136_15.B W136_15.C W136_15.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_15.weight, W136_15.pafs⟩

theorem r16 : GSRealizes 34 16 W136_16.A W136_16.B W136_16.C W136_16.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_16.weight, W136_16.pafs⟩

theorem r17 : GSRealizes 34 17 W136_17.A W136_17.B W136_17.C W136_17.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_17.weight, W136_17.pafs⟩

theorem r18 : GSRealizes 34 18 W136_18.A W136_18.B W136_18.C W136_18.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_18.weight, W136_18.pafs⟩

theorem r19 : GSRealizes 34 19 W136_19.A W136_19.B W136_19.C W136_19.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_19.weight, W136_19.pafs⟩

theorem r20 : GSRealizes 34 20 W136_20.A W136_20.B W136_20.C W136_20.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_20.weight, W136_20.pafs⟩

theorem r21 : GSRealizes 34 21 W136_21.A W136_21.B W136_21.C W136_21.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_21.weight, W136_21.pafs⟩

theorem r22 : GSRealizes 34 22 W136_22.A W136_22.B W136_22.C W136_22.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_22.weight, W136_22.pafs⟩

theorem r23 : GSRealizes 34 23 W136_23.A W136_23.B W136_23.C W136_23.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_23.weight, W136_23.pafs⟩

theorem r24 : GSRealizes 34 24 W136_24.A W136_24.B W136_24.C W136_24.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_24.weight, W136_24.pafs⟩

theorem r25 : GSRealizes 34 25 W136_25.A W136_25.B W136_25.C W136_25.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_25.weight, W136_25.pafs⟩

theorem r26 : GSRealizes 34 26 W136_26.A W136_26.B W136_26.C W136_26.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_26.weight, W136_26.pafs⟩

theorem r27 : GSRealizes 34 27 W136_27.A W136_27.B W136_27.C W136_27.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_27.weight, W136_27.pafs⟩

theorem r28 : GSRealizes 34 28 W136_28.A W136_28.B W136_28.C W136_28.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_28.weight, W136_28.pafs⟩

theorem r29 : GSRealizes 34 29 W136_29.A W136_29.B W136_29.C W136_29.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_29.weight, W136_29.pafs⟩

theorem r30 : GSRealizes 34 30 W136_30.A W136_30.B W136_30.C W136_30.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_30.weight, W136_30.pafs⟩

theorem r31 : GSRealizes 34 31 W136_31.A W136_31.B W136_31.C W136_31.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_31.weight, W136_31.pafs⟩

theorem r32 : GSRealizes 34 32 W136_32.A W136_32.B W136_32.C W136_32.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_32.weight, W136_32.pafs⟩

theorem r33 : GSRealizes 34 33 W136_33.A W136_33.B W136_33.C W136_33.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_33.weight, W136_33.pafs⟩

theorem r34 : GSRealizes 34 34 W136_34.A W136_34.B W136_34.C W136_34.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_34.weight, W136_34.pafs⟩

theorem r35 : GSRealizes 34 35 W136_35.A W136_35.B W136_35.C W136_35.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_35.weight, W136_35.pafs⟩

theorem r36 : GSRealizes 34 36 W136_36.A W136_36.B W136_36.C W136_36.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_36.weight, W136_36.pafs⟩

theorem r37 : GSRealizes 34 37 W136_37.A W136_37.B W136_37.C W136_37.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_37.weight, W136_37.pafs⟩

theorem r38 : GSRealizes 34 38 W136_38.A W136_38.B W136_38.C W136_38.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_38.weight, W136_38.pafs⟩

theorem r39 : GSRealizes 34 39 W136_39.A W136_39.B W136_39.C W136_39.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_39.weight, W136_39.pafs⟩

theorem r40 : GSRealizes 34 40 W136_40.A W136_40.B W136_40.C W136_40.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_40.weight, W136_40.pafs⟩

theorem r41 : GSRealizes 34 41 W136_41.A W136_41.B W136_41.C W136_41.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_41.weight, W136_41.pafs⟩

theorem r42 : GSRealizes 34 42 W136_42.A W136_42.B W136_42.C W136_42.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_42.weight, W136_42.pafs⟩

theorem r43 : GSRealizes 34 43 W136_43.A W136_43.B W136_43.C W136_43.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_43.weight, W136_43.pafs⟩

theorem r44 : GSRealizes 34 44 W136_44.A W136_44.B W136_44.C W136_44.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_44.weight, W136_44.pafs⟩

theorem r45 : GSRealizes 34 45 W136_45.A W136_45.B W136_45.C W136_45.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_45.weight, W136_45.pafs⟩

theorem r46 : GSRealizes 34 46 W136_46.A W136_46.B W136_46.C W136_46.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_46.weight, W136_46.pafs⟩

theorem r47 : GSRealizes 34 47 W136_47.A W136_47.B W136_47.C W136_47.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_47.weight, W136_47.pafs⟩

theorem r48 : GSRealizes 34 48 W136_48.A W136_48.B W136_48.C W136_48.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_48.weight, W136_48.pafs⟩

theorem r49 : GSRealizes 34 49 W136_49.A W136_49.B W136_49.C W136_49.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_49.weight, W136_49.pafs⟩

theorem r50 : GSRealizes 34 50 W136_50.A W136_50.B W136_50.C W136_50.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_50.weight, W136_50.pafs⟩

theorem r51 : GSRealizes 34 51 W136_51.A W136_51.B W136_51.C W136_51.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_51.weight, W136_51.pafs⟩

theorem r52 : GSRealizes 34 52 W136_52.A W136_52.B W136_52.C W136_52.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_52.weight, W136_52.pafs⟩

theorem r53 : GSRealizes 34 53 W136_53.A W136_53.B W136_53.C W136_53.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_53.weight, W136_53.pafs⟩

theorem r54 : GSRealizes 34 54 W136_54.A W136_54.B W136_54.C W136_54.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_54.weight, W136_54.pafs⟩

theorem r55 : GSRealizes 34 55 W136_55.A W136_55.B W136_55.C W136_55.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_55.weight, W136_55.pafs⟩

theorem r56 : GSRealizes 34 56 W136_56.A W136_56.B W136_56.C W136_56.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_56.weight, W136_56.pafs⟩

theorem r57 : GSRealizes 34 57 W136_57.A W136_57.B W136_57.C W136_57.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_57.weight, W136_57.pafs⟩

theorem r58 : GSRealizes 34 58 W136_58.A W136_58.B W136_58.C W136_58.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_58.weight, W136_58.pafs⟩

theorem r59 : GSRealizes 34 59 W136_59.A W136_59.B W136_59.C W136_59.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_59.weight, W136_59.pafs⟩

theorem r60 : GSRealizes 34 60 W136_60.A W136_60.B W136_60.C W136_60.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_60.weight, W136_60.pafs⟩

theorem r61 : GSRealizes 34 61 W136_61.A W136_61.B W136_61.C W136_61.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_61.weight, W136_61.pafs⟩

theorem r62 : GSRealizes 34 62 W136_62.A W136_62.B W136_62.C W136_62.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_62.weight, W136_62.pafs⟩

theorem r63 : GSRealizes 34 63 W136_63.A W136_63.B W136_63.C W136_63.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_63.weight, W136_63.pafs⟩

theorem r64 : GSRealizes 34 64 W136_64.A W136_64.B W136_64.C W136_64.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_64.weight, W136_64.pafs⟩

theorem r65 : GSRealizes 34 65 W136_65.A W136_65.B W136_65.C W136_65.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_65.weight, W136_65.pafs⟩

theorem r66 : GSRealizes 34 66 W136_66.A W136_66.B W136_66.C W136_66.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_66.weight, W136_66.pafs⟩

theorem r67 : GSRealizes 34 67 W136_67.A W136_67.B W136_67.C W136_67.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_67.weight, W136_67.pafs⟩

theorem r68 : GSRealizes 34 68 W136_68.A W136_68.B W136_68.C W136_68.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_68.weight, W136_68.pafs⟩

theorem r69 : GSRealizes 34 69 W136_69.A W136_69.B W136_69.C W136_69.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_69.weight, W136_69.pafs⟩

theorem r70 : GSRealizes 34 70 W136_70.A W136_70.B W136_70.C W136_70.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_70.weight, W136_70.pafs⟩

theorem r71 : GSRealizes 34 71 W136_71.A W136_71.B W136_71.C W136_71.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_71.weight, W136_71.pafs⟩

theorem r72 : GSRealizes 34 72 W136_72.A W136_72.B W136_72.C W136_72.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_72.weight, W136_72.pafs⟩

theorem r73 : GSRealizes 34 73 W136_73.A W136_73.B W136_73.C W136_73.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_73.weight, W136_73.pafs⟩

theorem r74 : GSRealizes 34 74 W136_74.A W136_74.B W136_74.C W136_74.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_74.weight, W136_74.pafs⟩

theorem r75 : GSRealizes 34 75 W136_75.A W136_75.B W136_75.C W136_75.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_75.weight, W136_75.pafs⟩

theorem r76 : GSRealizes 34 76 W136_76.A W136_76.B W136_76.C W136_76.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_76.weight, W136_76.pafs⟩

theorem r77 : GSRealizes 34 77 W136_77.A W136_77.B W136_77.C W136_77.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_77.weight, W136_77.pafs⟩

theorem r78 : GSRealizes 34 78 W136_78.A W136_78.B W136_78.C W136_78.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_78.weight, W136_78.pafs⟩

theorem r79 : GSRealizes 34 79 W136_79.A W136_79.B W136_79.C W136_79.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_79.weight, W136_79.pafs⟩

theorem r80 : GSRealizes 34 80 W136_80.A W136_80.B W136_80.C W136_80.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_80.weight, W136_80.pafs⟩

theorem r81 : GSRealizes 34 81 W136_81.A W136_81.B W136_81.C W136_81.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_81.weight, W136_81.pafs⟩

theorem r82 : GSRealizes 34 82 W136_82.A W136_82.B W136_82.C W136_82.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_82.weight, W136_82.pafs⟩

theorem r83 : GSRealizes 34 83 W136_83.A W136_83.B W136_83.C W136_83.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_83.weight, W136_83.pafs⟩

theorem r84 : GSRealizes 34 84 W136_84.A W136_84.B W136_84.C W136_84.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_84.weight, W136_84.pafs⟩

theorem r85 : GSRealizes 34 85 W136_85.A W136_85.B W136_85.C W136_85.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_85.weight, W136_85.pafs⟩

theorem r86 : GSRealizes 34 86 W136_86.A W136_86.B W136_86.C W136_86.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_86.weight, W136_86.pafs⟩

theorem r87 : GSRealizes 34 87 W136_87.A W136_87.B W136_87.C W136_87.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_87.weight, W136_87.pafs⟩

theorem r88 : GSRealizes 34 88 W136_88.A W136_88.B W136_88.C W136_88.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_88.weight, W136_88.pafs⟩

theorem r89 : GSRealizes 34 89 W136_89.A W136_89.B W136_89.C W136_89.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_89.weight, W136_89.pafs⟩

theorem r90 : GSRealizes 34 90 W136_90.A W136_90.B W136_90.C W136_90.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_90.weight, W136_90.pafs⟩

theorem r91 : GSRealizes 34 91 W136_91.A W136_91.B W136_91.C W136_91.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_91.weight, W136_91.pafs⟩

theorem r92 : GSRealizes 34 92 W136_92.A W136_92.B W136_92.C W136_92.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_92.weight, W136_92.pafs⟩

theorem r93 : GSRealizes 34 93 W136_93.A W136_93.B W136_93.C W136_93.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_93.weight, W136_93.pafs⟩

theorem r94 : GSRealizes 34 94 W136_94.A W136_94.B W136_94.C W136_94.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_94.weight, W136_94.pafs⟩

theorem r95 : GSRealizes 34 95 W136_95.A W136_95.B W136_95.C W136_95.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_95.weight, W136_95.pafs⟩

theorem r96 : GSRealizes 34 96 W136_96.A W136_96.B W136_96.C W136_96.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_96.weight, W136_96.pafs⟩

theorem r97 : GSRealizes 34 97 W136_97.A W136_97.B W136_97.C W136_97.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_97.weight, W136_97.pafs⟩

theorem r98 : GSRealizes 34 98 W136_98.A W136_98.B W136_98.C W136_98.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_98.weight, W136_98.pafs⟩

theorem r99 : GSRealizes 34 99 W136_99.A W136_99.B W136_99.C W136_99.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_99.weight, W136_99.pafs⟩

theorem r100 : GSRealizes 34 100 W136_100.A W136_100.B W136_100.C W136_100.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_100.weight, W136_100.pafs⟩

theorem r101 : GSRealizes 34 101 W136_101.A W136_101.B W136_101.C W136_101.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_101.weight, W136_101.pafs⟩

theorem r102 : GSRealizes 34 102 W136_102.A W136_102.B W136_102.C W136_102.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_102.weight, W136_102.pafs⟩

theorem r103 : GSRealizes 34 103 W136_103.A W136_103.B W136_103.C W136_103.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_103.weight, W136_103.pafs⟩

theorem r104 : GSRealizes 34 104 W136_104.A W136_104.B W136_104.C W136_104.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_104.weight, W136_104.pafs⟩

theorem r105 : GSRealizes 34 105 W136_105.A W136_105.B W136_105.C W136_105.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_105.weight, W136_105.pafs⟩

theorem r106 : GSRealizes 34 106 W136_106.A W136_106.B W136_106.C W136_106.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_106.weight, W136_106.pafs⟩

theorem r107 : GSRealizes 34 107 W136_107.A W136_107.B W136_107.C W136_107.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_107.weight, W136_107.pafs⟩

theorem r108 : GSRealizes 34 108 W136_108.A W136_108.B W136_108.C W136_108.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_108.weight, W136_108.pafs⟩

theorem r109 : GSRealizes 34 109 W136_109.A W136_109.B W136_109.C W136_109.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_109.weight, W136_109.pafs⟩

theorem r110 : GSRealizes 34 110 W136_110.A W136_110.B W136_110.C W136_110.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_110.weight, W136_110.pafs⟩

theorem r111 : GSRealizes 34 111 W136_111.A W136_111.B W136_111.C W136_111.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_111.weight, W136_111.pafs⟩

theorem r112 : GSRealizes 34 112 W136_112.A W136_112.B W136_112.C W136_112.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_112.weight, W136_112.pafs⟩

theorem r113 : GSRealizes 34 113 W136_113.A W136_113.B W136_113.C W136_113.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_113.weight, W136_113.pafs⟩

theorem r114 : GSRealizes 34 114 W136_114.A W136_114.B W136_114.C W136_114.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_114.weight, W136_114.pafs⟩

theorem r115 : GSRealizes 34 115 W136_115.A W136_115.B W136_115.C W136_115.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_115.weight, W136_115.pafs⟩

theorem r116 : GSRealizes 34 116 W136_116.A W136_116.B W136_116.C W136_116.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_116.weight, W136_116.pafs⟩

theorem r117 : GSRealizes 34 117 W136_117.A W136_117.B W136_117.C W136_117.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_117.weight, W136_117.pafs⟩

theorem r118 : GSRealizes 34 118 W136_118.A W136_118.B W136_118.C W136_118.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_118.weight, W136_118.pafs⟩

theorem r119 : GSRealizes 34 119 W136_119.A W136_119.B W136_119.C W136_119.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_119.weight, W136_119.pafs⟩

theorem r120 : GSRealizes 34 120 W136_120.A W136_120.B W136_120.C W136_120.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_120.weight, W136_120.pafs⟩

theorem r121 : GSRealizes 34 121 W136_121.A W136_121.B W136_121.C W136_121.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_121.weight, W136_121.pafs⟩

theorem r122 : GSRealizes 34 122 W136_122.A W136_122.B W136_122.C W136_122.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_122.weight, W136_122.pafs⟩

theorem r123 : GSRealizes 34 123 W136_123.A W136_123.B W136_123.C W136_123.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_123.weight, W136_123.pafs⟩

theorem r124 : GSRealizes 34 124 W136_124.A W136_124.B W136_124.C W136_124.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_124.weight, W136_124.pafs⟩

theorem r125 : GSRealizes 34 125 W136_125.A W136_125.B W136_125.C W136_125.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_125.weight, W136_125.pafs⟩

theorem r126 : GSRealizes 34 126 W136_126.A W136_126.B W136_126.C W136_126.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_126.weight, W136_126.pafs⟩

theorem r127 : GSRealizes 34 127 W136_127.A W136_127.B W136_127.C W136_127.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_127.weight, W136_127.pafs⟩

theorem r128 : GSRealizes 34 128 W136_128.A W136_128.B W136_128.C W136_128.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_128.weight, W136_128.pafs⟩

theorem r129 : GSRealizes 34 129 W136_129.A W136_129.B W136_129.C W136_129.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_129.weight, W136_129.pafs⟩

theorem r130 : GSRealizes 34 130 W136_130.A W136_130.B W136_130.C W136_130.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_130.weight, W136_130.pafs⟩

theorem r131 : GSRealizes 34 131 W136_131.A W136_131.B W136_131.C W136_131.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_131.weight, W136_131.pafs⟩

theorem r132 : GSRealizes 34 132 W136_132.A W136_132.B W136_132.C W136_132.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_132.weight, W136_132.pafs⟩

theorem r133 : GSRealizes 34 133 W136_133.A W136_133.B W136_133.C W136_133.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_133.weight, W136_133.pafs⟩

theorem r134 : GSRealizes 34 134 W136_134.A W136_134.B W136_134.C W136_134.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_134.weight, W136_134.pafs⟩

theorem r136 : GSRealizes 34 136 W136_136.A W136_136.B W136_136.C W136_136.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W136_136.weight, W136_136.pafs⟩

end W136_All

/-- For every `k ≤ 136` there is a `{0, 1, -1}` matrix `W` of order 136 with
`W * Wᵀ = k • 1`, and it comes from an explicit 4-circulant Goethals-Seidel
quadruple `A B C D : ZMod 34 → ℤ`. -/
theorem weighing_136_all_gs (k : ℕ) (hk : k ≤ 136) (hne135 : k ≠ 135) :
    (∃ W : Matrix (Fin 136) (Fin 136) ℤ,
      (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
      W * W.transpose = (k : ℤ) • (1 : Matrix _ _ ℤ)) ∧
    ∃ A B C D : ZMod 34 → ℤ, GSRealizes 34 k A B C D ∧
      gs A B C D * (gs A B C D).transpose = (k : ℤ) • (1 : Matrix _ _ ℤ) := by
  suffices h : ∃ A B C D : ZMod 34 → ℤ, GSRealizes 34 k A B C D by
    obtain ⟨A, B, C, D, hr⟩ := h
    exact ⟨hr.spec.2, A, B, C, D, hr, hr.spec.1⟩
  interval_cases k
  · exact ⟨_, _, _, _, W136_All.r0⟩
  · exact ⟨_, _, _, _, W136_All.r1⟩
  · exact ⟨_, _, _, _, W136_All.r2⟩
  · exact ⟨_, _, _, _, W136_All.r3⟩
  · exact ⟨_, _, _, _, W136_All.r4⟩
  · exact ⟨_, _, _, _, W136_All.r5⟩
  · exact ⟨_, _, _, _, W136_All.r6⟩
  · exact ⟨_, _, _, _, W136_All.r7⟩
  · exact ⟨_, _, _, _, W136_All.r8⟩
  · exact ⟨_, _, _, _, W136_All.r9⟩
  · exact ⟨_, _, _, _, W136_All.r10⟩
  · exact ⟨_, _, _, _, W136_All.r11⟩
  · exact ⟨_, _, _, _, W136_All.r12⟩
  · exact ⟨_, _, _, _, W136_All.r13⟩
  · exact ⟨_, _, _, _, W136_All.r14⟩
  · exact ⟨_, _, _, _, W136_All.r15⟩
  · exact ⟨_, _, _, _, W136_All.r16⟩
  · exact ⟨_, _, _, _, W136_All.r17⟩
  · exact ⟨_, _, _, _, W136_All.r18⟩
  · exact ⟨_, _, _, _, W136_All.r19⟩
  · exact ⟨_, _, _, _, W136_All.r20⟩
  · exact ⟨_, _, _, _, W136_All.r21⟩
  · exact ⟨_, _, _, _, W136_All.r22⟩
  · exact ⟨_, _, _, _, W136_All.r23⟩
  · exact ⟨_, _, _, _, W136_All.r24⟩
  · exact ⟨_, _, _, _, W136_All.r25⟩
  · exact ⟨_, _, _, _, W136_All.r26⟩
  · exact ⟨_, _, _, _, W136_All.r27⟩
  · exact ⟨_, _, _, _, W136_All.r28⟩
  · exact ⟨_, _, _, _, W136_All.r29⟩
  · exact ⟨_, _, _, _, W136_All.r30⟩
  · exact ⟨_, _, _, _, W136_All.r31⟩
  · exact ⟨_, _, _, _, W136_All.r32⟩
  · exact ⟨_, _, _, _, W136_All.r33⟩
  · exact ⟨_, _, _, _, W136_All.r34⟩
  · exact ⟨_, _, _, _, W136_All.r35⟩
  · exact ⟨_, _, _, _, W136_All.r36⟩
  · exact ⟨_, _, _, _, W136_All.r37⟩
  · exact ⟨_, _, _, _, W136_All.r38⟩
  · exact ⟨_, _, _, _, W136_All.r39⟩
  · exact ⟨_, _, _, _, W136_All.r40⟩
  · exact ⟨_, _, _, _, W136_All.r41⟩
  · exact ⟨_, _, _, _, W136_All.r42⟩
  · exact ⟨_, _, _, _, W136_All.r43⟩
  · exact ⟨_, _, _, _, W136_All.r44⟩
  · exact ⟨_, _, _, _, W136_All.r45⟩
  · exact ⟨_, _, _, _, W136_All.r46⟩
  · exact ⟨_, _, _, _, W136_All.r47⟩
  · exact ⟨_, _, _, _, W136_All.r48⟩
  · exact ⟨_, _, _, _, W136_All.r49⟩
  · exact ⟨_, _, _, _, W136_All.r50⟩
  · exact ⟨_, _, _, _, W136_All.r51⟩
  · exact ⟨_, _, _, _, W136_All.r52⟩
  · exact ⟨_, _, _, _, W136_All.r53⟩
  · exact ⟨_, _, _, _, W136_All.r54⟩
  · exact ⟨_, _, _, _, W136_All.r55⟩
  · exact ⟨_, _, _, _, W136_All.r56⟩
  · exact ⟨_, _, _, _, W136_All.r57⟩
  · exact ⟨_, _, _, _, W136_All.r58⟩
  · exact ⟨_, _, _, _, W136_All.r59⟩
  · exact ⟨_, _, _, _, W136_All.r60⟩
  · exact ⟨_, _, _, _, W136_All.r61⟩
  · exact ⟨_, _, _, _, W136_All.r62⟩
  · exact ⟨_, _, _, _, W136_All.r63⟩
  · exact ⟨_, _, _, _, W136_All.r64⟩
  · exact ⟨_, _, _, _, W136_All.r65⟩
  · exact ⟨_, _, _, _, W136_All.r66⟩
  · exact ⟨_, _, _, _, W136_All.r67⟩
  · exact ⟨_, _, _, _, W136_All.r68⟩
  · exact ⟨_, _, _, _, W136_All.r69⟩
  · exact ⟨_, _, _, _, W136_All.r70⟩
  · exact ⟨_, _, _, _, W136_All.r71⟩
  · exact ⟨_, _, _, _, W136_All.r72⟩
  · exact ⟨_, _, _, _, W136_All.r73⟩
  · exact ⟨_, _, _, _, W136_All.r74⟩
  · exact ⟨_, _, _, _, W136_All.r75⟩
  · exact ⟨_, _, _, _, W136_All.r76⟩
  · exact ⟨_, _, _, _, W136_All.r77⟩
  · exact ⟨_, _, _, _, W136_All.r78⟩
  · exact ⟨_, _, _, _, W136_All.r79⟩
  · exact ⟨_, _, _, _, W136_All.r80⟩
  · exact ⟨_, _, _, _, W136_All.r81⟩
  · exact ⟨_, _, _, _, W136_All.r82⟩
  · exact ⟨_, _, _, _, W136_All.r83⟩
  · exact ⟨_, _, _, _, W136_All.r84⟩
  · exact ⟨_, _, _, _, W136_All.r85⟩
  · exact ⟨_, _, _, _, W136_All.r86⟩
  · exact ⟨_, _, _, _, W136_All.r87⟩
  · exact ⟨_, _, _, _, W136_All.r88⟩
  · exact ⟨_, _, _, _, W136_All.r89⟩
  · exact ⟨_, _, _, _, W136_All.r90⟩
  · exact ⟨_, _, _, _, W136_All.r91⟩
  · exact ⟨_, _, _, _, W136_All.r92⟩
  · exact ⟨_, _, _, _, W136_All.r93⟩
  · exact ⟨_, _, _, _, W136_All.r94⟩
  · exact ⟨_, _, _, _, W136_All.r95⟩
  · exact ⟨_, _, _, _, W136_All.r96⟩
  · exact ⟨_, _, _, _, W136_All.r97⟩
  · exact ⟨_, _, _, _, W136_All.r98⟩
  · exact ⟨_, _, _, _, W136_All.r99⟩
  · exact ⟨_, _, _, _, W136_All.r100⟩
  · exact ⟨_, _, _, _, W136_All.r101⟩
  · exact ⟨_, _, _, _, W136_All.r102⟩
  · exact ⟨_, _, _, _, W136_All.r103⟩
  · exact ⟨_, _, _, _, W136_All.r104⟩
  · exact ⟨_, _, _, _, W136_All.r105⟩
  · exact ⟨_, _, _, _, W136_All.r106⟩
  · exact ⟨_, _, _, _, W136_All.r107⟩
  · exact ⟨_, _, _, _, W136_All.r108⟩
  · exact ⟨_, _, _, _, W136_All.r109⟩
  · exact ⟨_, _, _, _, W136_All.r110⟩
  · exact ⟨_, _, _, _, W136_All.r111⟩
  · exact ⟨_, _, _, _, W136_All.r112⟩
  · exact ⟨_, _, _, _, W136_All.r113⟩
  · exact ⟨_, _, _, _, W136_All.r114⟩
  · exact ⟨_, _, _, _, W136_All.r115⟩
  · exact ⟨_, _, _, _, W136_All.r116⟩
  · exact ⟨_, _, _, _, W136_All.r117⟩
  · exact ⟨_, _, _, _, W136_All.r118⟩
  · exact ⟨_, _, _, _, W136_All.r119⟩
  · exact ⟨_, _, _, _, W136_All.r120⟩
  · exact ⟨_, _, _, _, W136_All.r121⟩
  · exact ⟨_, _, _, _, W136_All.r122⟩
  · exact ⟨_, _, _, _, W136_All.r123⟩
  · exact ⟨_, _, _, _, W136_All.r124⟩
  · exact ⟨_, _, _, _, W136_All.r125⟩
  · exact ⟨_, _, _, _, W136_All.r126⟩
  · exact ⟨_, _, _, _, W136_All.r127⟩
  · exact ⟨_, _, _, _, W136_All.r128⟩
  · exact ⟨_, _, _, _, W136_All.r129⟩
  · exact ⟨_, _, _, _, W136_All.r130⟩
  · exact ⟨_, _, _, _, W136_All.r131⟩
  · exact ⟨_, _, _, _, W136_All.r132⟩
  · exact ⟨_, _, _, _, W136_All.r133⟩
  · exact ⟨_, _, _, _, W136_All.r134⟩
  · exact (hne135 rfl).elim
  · exact ⟨_, _, _, _, W136_All.r136⟩

end GSW
