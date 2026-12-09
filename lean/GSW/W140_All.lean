import GSW.Realize
import GSW.W140_0
import GSW.W140_1
import GSW.W140_2
import GSW.W140_3
import GSW.W140_4
import GSW.W140_5
import GSW.W140_6
import GSW.W140_7
import GSW.W140_8
import GSW.W140_9
import GSW.W140_10
import GSW.W140_11
import GSW.W140_12
import GSW.W140_13
import GSW.W140_14
import GSW.W140_15
import GSW.W140_16
import GSW.W140_17
import GSW.W140_18
import GSW.W140_19
import GSW.W140_20
import GSW.W140_21
import GSW.W140_22
import GSW.W140_23
import GSW.W140_24
import GSW.W140_25
import GSW.W140_26
import GSW.W140_27
import GSW.W140_28
import GSW.W140_29
import GSW.W140_30
import GSW.W140_31
import GSW.W140_32
import GSW.W140_33
import GSW.W140_34
import GSW.W140_35
import GSW.W140_36
import GSW.W140_37
import GSW.W140_38
import GSW.W140_39
import GSW.W140_40
import GSW.W140_41
import GSW.W140_42
import GSW.W140_43
import GSW.W140_44
import GSW.W140_45
import GSW.W140_46
import GSW.W140_47
import GSW.W140_48
import GSW.W140_49
import GSW.W140_50
import GSW.W140_51
import GSW.W140_52
import GSW.W140_53
import GSW.W140_54
import GSW.W140_55
import GSW.W140_56
import GSW.W140_57
import GSW.W140_58
import GSW.W140_59
import GSW.W140_60
import GSW.W140_61
import GSW.W140_62
import GSW.W140_63
import GSW.W140_64
import GSW.W140_65
import GSW.W140_66
import GSW.W140_67
import GSW.W140_68
import GSW.W140_69
import GSW.W140_70
import GSW.W140_71
import GSW.W140_72
import GSW.W140_73
import GSW.W140_74
import GSW.W140_75
import GSW.W140_76
import GSW.W140_77
import GSW.W140_78
import GSW.W140_79
import GSW.W140_80
import GSW.W140_81
import GSW.W140_82
import GSW.W140_83
import GSW.W140_84
import GSW.W140_85
import GSW.W140_86
import GSW.W140_87
import GSW.W140_88
import GSW.W140_89
import GSW.W140_90
import GSW.W140_91
import GSW.W140_92
import GSW.W140_93
import GSW.W140_94
import GSW.W140_95
import GSW.W140_96
import GSW.W140_97
import GSW.W140_98
import GSW.W140_99
import GSW.W140_100
import GSW.W140_101
import GSW.W140_102
import GSW.W140_103
import GSW.W140_104
import GSW.W140_105
import GSW.W140_106
import GSW.W140_107
import GSW.W140_108
import GSW.W140_109
import GSW.W140_110
import GSW.W140_111
import GSW.W140_112
import GSW.W140_113
import GSW.W140_114
import GSW.W140_115
import GSW.W140_116
import GSW.W140_117
import GSW.W140_118
import GSW.W140_119
import GSW.W140_120
import GSW.W140_121
import GSW.W140_122
import GSW.W140_123
import GSW.W140_124
import GSW.W140_125
import GSW.W140_126
import GSW.W140_127
import GSW.W140_128
import GSW.W140_129
import GSW.W140_130
import GSW.W140_131
import GSW.W140_132
import GSW.W140_133
import GSW.W140_134
import GSW.W140_135
import GSW.W140_136
import GSW.W140_137
import GSW.W140_138
import GSW.W140_140

/-! Every weight `k = 0..140` except 139 (no GS witness found there; W(n, n-1) is cited from a skew-Hadamard matrix of order n): an explicit Goethals-Seidel witness for W(140, k). -/

namespace GSW
namespace W140_All

theorem r0 : GSRealizes 35 0 W140_0.A W140_0.B W140_0.C W140_0.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_0.weight, W140_0.pafs⟩

theorem r1 : GSRealizes 35 1 W140_1.A W140_1.B W140_1.C W140_1.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_1.weight, W140_1.pafs⟩

theorem r2 : GSRealizes 35 2 W140_2.A W140_2.B W140_2.C W140_2.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_2.weight, W140_2.pafs⟩

theorem r3 : GSRealizes 35 3 W140_3.A W140_3.B W140_3.C W140_3.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_3.weight, W140_3.pafs⟩

theorem r4 : GSRealizes 35 4 W140_4.A W140_4.B W140_4.C W140_4.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_4.weight, W140_4.pafs⟩

theorem r5 : GSRealizes 35 5 W140_5.A W140_5.B W140_5.C W140_5.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_5.weight, W140_5.pafs⟩

theorem r6 : GSRealizes 35 6 W140_6.A W140_6.B W140_6.C W140_6.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_6.weight, W140_6.pafs⟩

theorem r7 : GSRealizes 35 7 W140_7.A W140_7.B W140_7.C W140_7.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_7.weight, W140_7.pafs⟩

theorem r8 : GSRealizes 35 8 W140_8.A W140_8.B W140_8.C W140_8.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_8.weight, W140_8.pafs⟩

theorem r9 : GSRealizes 35 9 W140_9.A W140_9.B W140_9.C W140_9.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_9.weight, W140_9.pafs⟩

theorem r10 : GSRealizes 35 10 W140_10.A W140_10.B W140_10.C W140_10.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_10.weight, W140_10.pafs⟩

theorem r11 : GSRealizes 35 11 W140_11.A W140_11.B W140_11.C W140_11.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_11.weight, W140_11.pafs⟩

theorem r12 : GSRealizes 35 12 W140_12.A W140_12.B W140_12.C W140_12.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_12.weight, W140_12.pafs⟩

theorem r13 : GSRealizes 35 13 W140_13.A W140_13.B W140_13.C W140_13.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_13.weight, W140_13.pafs⟩

theorem r14 : GSRealizes 35 14 W140_14.A W140_14.B W140_14.C W140_14.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_14.weight, W140_14.pafs⟩

theorem r15 : GSRealizes 35 15 W140_15.A W140_15.B W140_15.C W140_15.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_15.weight, W140_15.pafs⟩

theorem r16 : GSRealizes 35 16 W140_16.A W140_16.B W140_16.C W140_16.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_16.weight, W140_16.pafs⟩

theorem r17 : GSRealizes 35 17 W140_17.A W140_17.B W140_17.C W140_17.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_17.weight, W140_17.pafs⟩

theorem r18 : GSRealizes 35 18 W140_18.A W140_18.B W140_18.C W140_18.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_18.weight, W140_18.pafs⟩

theorem r19 : GSRealizes 35 19 W140_19.A W140_19.B W140_19.C W140_19.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_19.weight, W140_19.pafs⟩

theorem r20 : GSRealizes 35 20 W140_20.A W140_20.B W140_20.C W140_20.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_20.weight, W140_20.pafs⟩

theorem r21 : GSRealizes 35 21 W140_21.A W140_21.B W140_21.C W140_21.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_21.weight, W140_21.pafs⟩

theorem r22 : GSRealizes 35 22 W140_22.A W140_22.B W140_22.C W140_22.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_22.weight, W140_22.pafs⟩

theorem r23 : GSRealizes 35 23 W140_23.A W140_23.B W140_23.C W140_23.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_23.weight, W140_23.pafs⟩

theorem r24 : GSRealizes 35 24 W140_24.A W140_24.B W140_24.C W140_24.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_24.weight, W140_24.pafs⟩

theorem r25 : GSRealizes 35 25 W140_25.A W140_25.B W140_25.C W140_25.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_25.weight, W140_25.pafs⟩

theorem r26 : GSRealizes 35 26 W140_26.A W140_26.B W140_26.C W140_26.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_26.weight, W140_26.pafs⟩

theorem r27 : GSRealizes 35 27 W140_27.A W140_27.B W140_27.C W140_27.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_27.weight, W140_27.pafs⟩

theorem r28 : GSRealizes 35 28 W140_28.A W140_28.B W140_28.C W140_28.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_28.weight, W140_28.pafs⟩

theorem r29 : GSRealizes 35 29 W140_29.A W140_29.B W140_29.C W140_29.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_29.weight, W140_29.pafs⟩

theorem r30 : GSRealizes 35 30 W140_30.A W140_30.B W140_30.C W140_30.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_30.weight, W140_30.pafs⟩

theorem r31 : GSRealizes 35 31 W140_31.A W140_31.B W140_31.C W140_31.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_31.weight, W140_31.pafs⟩

theorem r32 : GSRealizes 35 32 W140_32.A W140_32.B W140_32.C W140_32.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_32.weight, W140_32.pafs⟩

theorem r33 : GSRealizes 35 33 W140_33.A W140_33.B W140_33.C W140_33.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_33.weight, W140_33.pafs⟩

theorem r34 : GSRealizes 35 34 W140_34.A W140_34.B W140_34.C W140_34.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_34.weight, W140_34.pafs⟩

theorem r35 : GSRealizes 35 35 W140_35.A W140_35.B W140_35.C W140_35.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_35.weight, W140_35.pafs⟩

theorem r36 : GSRealizes 35 36 W140_36.A W140_36.B W140_36.C W140_36.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_36.weight, W140_36.pafs⟩

theorem r37 : GSRealizes 35 37 W140_37.A W140_37.B W140_37.C W140_37.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_37.weight, W140_37.pafs⟩

theorem r38 : GSRealizes 35 38 W140_38.A W140_38.B W140_38.C W140_38.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_38.weight, W140_38.pafs⟩

theorem r39 : GSRealizes 35 39 W140_39.A W140_39.B W140_39.C W140_39.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_39.weight, W140_39.pafs⟩

theorem r40 : GSRealizes 35 40 W140_40.A W140_40.B W140_40.C W140_40.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_40.weight, W140_40.pafs⟩

theorem r41 : GSRealizes 35 41 W140_41.A W140_41.B W140_41.C W140_41.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_41.weight, W140_41.pafs⟩

theorem r42 : GSRealizes 35 42 W140_42.A W140_42.B W140_42.C W140_42.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_42.weight, W140_42.pafs⟩

theorem r43 : GSRealizes 35 43 W140_43.A W140_43.B W140_43.C W140_43.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_43.weight, W140_43.pafs⟩

theorem r44 : GSRealizes 35 44 W140_44.A W140_44.B W140_44.C W140_44.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_44.weight, W140_44.pafs⟩

theorem r45 : GSRealizes 35 45 W140_45.A W140_45.B W140_45.C W140_45.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_45.weight, W140_45.pafs⟩

theorem r46 : GSRealizes 35 46 W140_46.A W140_46.B W140_46.C W140_46.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_46.weight, W140_46.pafs⟩

theorem r47 : GSRealizes 35 47 W140_47.A W140_47.B W140_47.C W140_47.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_47.weight, W140_47.pafs⟩

theorem r48 : GSRealizes 35 48 W140_48.A W140_48.B W140_48.C W140_48.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_48.weight, W140_48.pafs⟩

theorem r49 : GSRealizes 35 49 W140_49.A W140_49.B W140_49.C W140_49.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_49.weight, W140_49.pafs⟩

theorem r50 : GSRealizes 35 50 W140_50.A W140_50.B W140_50.C W140_50.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_50.weight, W140_50.pafs⟩

theorem r51 : GSRealizes 35 51 W140_51.A W140_51.B W140_51.C W140_51.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_51.weight, W140_51.pafs⟩

theorem r52 : GSRealizes 35 52 W140_52.A W140_52.B W140_52.C W140_52.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_52.weight, W140_52.pafs⟩

theorem r53 : GSRealizes 35 53 W140_53.A W140_53.B W140_53.C W140_53.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_53.weight, W140_53.pafs⟩

theorem r54 : GSRealizes 35 54 W140_54.A W140_54.B W140_54.C W140_54.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_54.weight, W140_54.pafs⟩

theorem r55 : GSRealizes 35 55 W140_55.A W140_55.B W140_55.C W140_55.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_55.weight, W140_55.pafs⟩

theorem r56 : GSRealizes 35 56 W140_56.A W140_56.B W140_56.C W140_56.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_56.weight, W140_56.pafs⟩

theorem r57 : GSRealizes 35 57 W140_57.A W140_57.B W140_57.C W140_57.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_57.weight, W140_57.pafs⟩

theorem r58 : GSRealizes 35 58 W140_58.A W140_58.B W140_58.C W140_58.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_58.weight, W140_58.pafs⟩

theorem r59 : GSRealizes 35 59 W140_59.A W140_59.B W140_59.C W140_59.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_59.weight, W140_59.pafs⟩

theorem r60 : GSRealizes 35 60 W140_60.A W140_60.B W140_60.C W140_60.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_60.weight, W140_60.pafs⟩

theorem r61 : GSRealizes 35 61 W140_61.A W140_61.B W140_61.C W140_61.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_61.weight, W140_61.pafs⟩

theorem r62 : GSRealizes 35 62 W140_62.A W140_62.B W140_62.C W140_62.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_62.weight, W140_62.pafs⟩

theorem r63 : GSRealizes 35 63 W140_63.A W140_63.B W140_63.C W140_63.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_63.weight, W140_63.pafs⟩

theorem r64 : GSRealizes 35 64 W140_64.A W140_64.B W140_64.C W140_64.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_64.weight, W140_64.pafs⟩

theorem r65 : GSRealizes 35 65 W140_65.A W140_65.B W140_65.C W140_65.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_65.weight, W140_65.pafs⟩

theorem r66 : GSRealizes 35 66 W140_66.A W140_66.B W140_66.C W140_66.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_66.weight, W140_66.pafs⟩

theorem r67 : GSRealizes 35 67 W140_67.A W140_67.B W140_67.C W140_67.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_67.weight, W140_67.pafs⟩

theorem r68 : GSRealizes 35 68 W140_68.A W140_68.B W140_68.C W140_68.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_68.weight, W140_68.pafs⟩

theorem r69 : GSRealizes 35 69 W140_69.A W140_69.B W140_69.C W140_69.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_69.weight, W140_69.pafs⟩

theorem r70 : GSRealizes 35 70 W140_70.A W140_70.B W140_70.C W140_70.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_70.weight, W140_70.pafs⟩

theorem r71 : GSRealizes 35 71 W140_71.A W140_71.B W140_71.C W140_71.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_71.weight, W140_71.pafs⟩

theorem r72 : GSRealizes 35 72 W140_72.A W140_72.B W140_72.C W140_72.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_72.weight, W140_72.pafs⟩

theorem r73 : GSRealizes 35 73 W140_73.A W140_73.B W140_73.C W140_73.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_73.weight, W140_73.pafs⟩

theorem r74 : GSRealizes 35 74 W140_74.A W140_74.B W140_74.C W140_74.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_74.weight, W140_74.pafs⟩

theorem r75 : GSRealizes 35 75 W140_75.A W140_75.B W140_75.C W140_75.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_75.weight, W140_75.pafs⟩

theorem r76 : GSRealizes 35 76 W140_76.A W140_76.B W140_76.C W140_76.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_76.weight, W140_76.pafs⟩

theorem r77 : GSRealizes 35 77 W140_77.A W140_77.B W140_77.C W140_77.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_77.weight, W140_77.pafs⟩

theorem r78 : GSRealizes 35 78 W140_78.A W140_78.B W140_78.C W140_78.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_78.weight, W140_78.pafs⟩

theorem r79 : GSRealizes 35 79 W140_79.A W140_79.B W140_79.C W140_79.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_79.weight, W140_79.pafs⟩

theorem r80 : GSRealizes 35 80 W140_80.A W140_80.B W140_80.C W140_80.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_80.weight, W140_80.pafs⟩

theorem r81 : GSRealizes 35 81 W140_81.A W140_81.B W140_81.C W140_81.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_81.weight, W140_81.pafs⟩

theorem r82 : GSRealizes 35 82 W140_82.A W140_82.B W140_82.C W140_82.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_82.weight, W140_82.pafs⟩

theorem r83 : GSRealizes 35 83 W140_83.A W140_83.B W140_83.C W140_83.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_83.weight, W140_83.pafs⟩

theorem r84 : GSRealizes 35 84 W140_84.A W140_84.B W140_84.C W140_84.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_84.weight, W140_84.pafs⟩

theorem r85 : GSRealizes 35 85 W140_85.A W140_85.B W140_85.C W140_85.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_85.weight, W140_85.pafs⟩

theorem r86 : GSRealizes 35 86 W140_86.A W140_86.B W140_86.C W140_86.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_86.weight, W140_86.pafs⟩

theorem r87 : GSRealizes 35 87 W140_87.A W140_87.B W140_87.C W140_87.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_87.weight, W140_87.pafs⟩

theorem r88 : GSRealizes 35 88 W140_88.A W140_88.B W140_88.C W140_88.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_88.weight, W140_88.pafs⟩

theorem r89 : GSRealizes 35 89 W140_89.A W140_89.B W140_89.C W140_89.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_89.weight, W140_89.pafs⟩

theorem r90 : GSRealizes 35 90 W140_90.A W140_90.B W140_90.C W140_90.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_90.weight, W140_90.pafs⟩

theorem r91 : GSRealizes 35 91 W140_91.A W140_91.B W140_91.C W140_91.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_91.weight, W140_91.pafs⟩

theorem r92 : GSRealizes 35 92 W140_92.A W140_92.B W140_92.C W140_92.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_92.weight, W140_92.pafs⟩

theorem r93 : GSRealizes 35 93 W140_93.A W140_93.B W140_93.C W140_93.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_93.weight, W140_93.pafs⟩

theorem r94 : GSRealizes 35 94 W140_94.A W140_94.B W140_94.C W140_94.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_94.weight, W140_94.pafs⟩

theorem r95 : GSRealizes 35 95 W140_95.A W140_95.B W140_95.C W140_95.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_95.weight, W140_95.pafs⟩

theorem r96 : GSRealizes 35 96 W140_96.A W140_96.B W140_96.C W140_96.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_96.weight, W140_96.pafs⟩

theorem r97 : GSRealizes 35 97 W140_97.A W140_97.B W140_97.C W140_97.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_97.weight, W140_97.pafs⟩

theorem r98 : GSRealizes 35 98 W140_98.A W140_98.B W140_98.C W140_98.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_98.weight, W140_98.pafs⟩

theorem r99 : GSRealizes 35 99 W140_99.A W140_99.B W140_99.C W140_99.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_99.weight, W140_99.pafs⟩

theorem r100 : GSRealizes 35 100 W140_100.A W140_100.B W140_100.C W140_100.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_100.weight, W140_100.pafs⟩

theorem r101 : GSRealizes 35 101 W140_101.A W140_101.B W140_101.C W140_101.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_101.weight, W140_101.pafs⟩

theorem r102 : GSRealizes 35 102 W140_102.A W140_102.B W140_102.C W140_102.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_102.weight, W140_102.pafs⟩

theorem r103 : GSRealizes 35 103 W140_103.A W140_103.B W140_103.C W140_103.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_103.weight, W140_103.pafs⟩

theorem r104 : GSRealizes 35 104 W140_104.A W140_104.B W140_104.C W140_104.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_104.weight, W140_104.pafs⟩

theorem r105 : GSRealizes 35 105 W140_105.A W140_105.B W140_105.C W140_105.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_105.weight, W140_105.pafs⟩

theorem r106 : GSRealizes 35 106 W140_106.A W140_106.B W140_106.C W140_106.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_106.weight, W140_106.pafs⟩

theorem r107 : GSRealizes 35 107 W140_107.A W140_107.B W140_107.C W140_107.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_107.weight, W140_107.pafs⟩

theorem r108 : GSRealizes 35 108 W140_108.A W140_108.B W140_108.C W140_108.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_108.weight, W140_108.pafs⟩

theorem r109 : GSRealizes 35 109 W140_109.A W140_109.B W140_109.C W140_109.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_109.weight, W140_109.pafs⟩

theorem r110 : GSRealizes 35 110 W140_110.A W140_110.B W140_110.C W140_110.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_110.weight, W140_110.pafs⟩

theorem r111 : GSRealizes 35 111 W140_111.A W140_111.B W140_111.C W140_111.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_111.weight, W140_111.pafs⟩

theorem r112 : GSRealizes 35 112 W140_112.A W140_112.B W140_112.C W140_112.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_112.weight, W140_112.pafs⟩

theorem r113 : GSRealizes 35 113 W140_113.A W140_113.B W140_113.C W140_113.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_113.weight, W140_113.pafs⟩

theorem r114 : GSRealizes 35 114 W140_114.A W140_114.B W140_114.C W140_114.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_114.weight, W140_114.pafs⟩

theorem r115 : GSRealizes 35 115 W140_115.A W140_115.B W140_115.C W140_115.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_115.weight, W140_115.pafs⟩

theorem r116 : GSRealizes 35 116 W140_116.A W140_116.B W140_116.C W140_116.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_116.weight, W140_116.pafs⟩

theorem r117 : GSRealizes 35 117 W140_117.A W140_117.B W140_117.C W140_117.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_117.weight, W140_117.pafs⟩

theorem r118 : GSRealizes 35 118 W140_118.A W140_118.B W140_118.C W140_118.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_118.weight, W140_118.pafs⟩

theorem r119 : GSRealizes 35 119 W140_119.A W140_119.B W140_119.C W140_119.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_119.weight, W140_119.pafs⟩

theorem r120 : GSRealizes 35 120 W140_120.A W140_120.B W140_120.C W140_120.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_120.weight, W140_120.pafs⟩

theorem r121 : GSRealizes 35 121 W140_121.A W140_121.B W140_121.C W140_121.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_121.weight, W140_121.pafs⟩

theorem r122 : GSRealizes 35 122 W140_122.A W140_122.B W140_122.C W140_122.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_122.weight, W140_122.pafs⟩

theorem r123 : GSRealizes 35 123 W140_123.A W140_123.B W140_123.C W140_123.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_123.weight, W140_123.pafs⟩

theorem r124 : GSRealizes 35 124 W140_124.A W140_124.B W140_124.C W140_124.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_124.weight, W140_124.pafs⟩

theorem r125 : GSRealizes 35 125 W140_125.A W140_125.B W140_125.C W140_125.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_125.weight, W140_125.pafs⟩

theorem r126 : GSRealizes 35 126 W140_126.A W140_126.B W140_126.C W140_126.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_126.weight, W140_126.pafs⟩

theorem r127 : GSRealizes 35 127 W140_127.A W140_127.B W140_127.C W140_127.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_127.weight, W140_127.pafs⟩

theorem r128 : GSRealizes 35 128 W140_128.A W140_128.B W140_128.C W140_128.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_128.weight, W140_128.pafs⟩

theorem r129 : GSRealizes 35 129 W140_129.A W140_129.B W140_129.C W140_129.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_129.weight, W140_129.pafs⟩

theorem r130 : GSRealizes 35 130 W140_130.A W140_130.B W140_130.C W140_130.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_130.weight, W140_130.pafs⟩

theorem r131 : GSRealizes 35 131 W140_131.A W140_131.B W140_131.C W140_131.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_131.weight, W140_131.pafs⟩

theorem r132 : GSRealizes 35 132 W140_132.A W140_132.B W140_132.C W140_132.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_132.weight, W140_132.pafs⟩

theorem r133 : GSRealizes 35 133 W140_133.A W140_133.B W140_133.C W140_133.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_133.weight, W140_133.pafs⟩

theorem r134 : GSRealizes 35 134 W140_134.A W140_134.B W140_134.C W140_134.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_134.weight, W140_134.pafs⟩

theorem r135 : GSRealizes 35 135 W140_135.A W140_135.B W140_135.C W140_135.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_135.weight, W140_135.pafs⟩

theorem r136 : GSRealizes 35 136 W140_136.A W140_136.B W140_136.C W140_136.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_136.weight, W140_136.pafs⟩

theorem r137 : GSRealizes 35 137 W140_137.A W140_137.B W140_137.C W140_137.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_137.weight, W140_137.pafs⟩

theorem r138 : GSRealizes 35 138 W140_138.A W140_138.B W140_138.C W140_138.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_138.weight, W140_138.pafs⟩

theorem r140 : GSRealizes 35 140 W140_140.A W140_140.B W140_140.C W140_140.D :=
  ⟨by unfold Tern; decide, by unfold Tern; decide, by unfold Tern; decide,
   by unfold Tern; decide, by simpa using W140_140.weight, W140_140.pafs⟩

end W140_All

/-- For every `k ≤ 140` there is a `{0, 1, -1}` matrix `W` of order 140 with
`W * Wᵀ = k • 1`, and it comes from an explicit 4-circulant Goethals-Seidel
quadruple `A B C D : ZMod 35 → ℤ`. -/
theorem weighing_140_all_gs (k : ℕ) (hk : k ≤ 140) (hne139 : k ≠ 139) :
    (∃ W : Matrix (Fin 140) (Fin 140) ℤ,
      (∀ i j, W i j = 0 ∨ W i j = 1 ∨ W i j = -1) ∧
      W * W.transpose = (k : ℤ) • (1 : Matrix _ _ ℤ)) ∧
    ∃ A B C D : ZMod 35 → ℤ, GSRealizes 35 k A B C D ∧
      gs A B C D * (gs A B C D).transpose = (k : ℤ) • (1 : Matrix _ _ ℤ) := by
  suffices h : ∃ A B C D : ZMod 35 → ℤ, GSRealizes 35 k A B C D by
    obtain ⟨A, B, C, D, hr⟩ := h
    exact ⟨hr.spec.2, A, B, C, D, hr, hr.spec.1⟩
  interval_cases k
  · exact ⟨_, _, _, _, W140_All.r0⟩
  · exact ⟨_, _, _, _, W140_All.r1⟩
  · exact ⟨_, _, _, _, W140_All.r2⟩
  · exact ⟨_, _, _, _, W140_All.r3⟩
  · exact ⟨_, _, _, _, W140_All.r4⟩
  · exact ⟨_, _, _, _, W140_All.r5⟩
  · exact ⟨_, _, _, _, W140_All.r6⟩
  · exact ⟨_, _, _, _, W140_All.r7⟩
  · exact ⟨_, _, _, _, W140_All.r8⟩
  · exact ⟨_, _, _, _, W140_All.r9⟩
  · exact ⟨_, _, _, _, W140_All.r10⟩
  · exact ⟨_, _, _, _, W140_All.r11⟩
  · exact ⟨_, _, _, _, W140_All.r12⟩
  · exact ⟨_, _, _, _, W140_All.r13⟩
  · exact ⟨_, _, _, _, W140_All.r14⟩
  · exact ⟨_, _, _, _, W140_All.r15⟩
  · exact ⟨_, _, _, _, W140_All.r16⟩
  · exact ⟨_, _, _, _, W140_All.r17⟩
  · exact ⟨_, _, _, _, W140_All.r18⟩
  · exact ⟨_, _, _, _, W140_All.r19⟩
  · exact ⟨_, _, _, _, W140_All.r20⟩
  · exact ⟨_, _, _, _, W140_All.r21⟩
  · exact ⟨_, _, _, _, W140_All.r22⟩
  · exact ⟨_, _, _, _, W140_All.r23⟩
  · exact ⟨_, _, _, _, W140_All.r24⟩
  · exact ⟨_, _, _, _, W140_All.r25⟩
  · exact ⟨_, _, _, _, W140_All.r26⟩
  · exact ⟨_, _, _, _, W140_All.r27⟩
  · exact ⟨_, _, _, _, W140_All.r28⟩
  · exact ⟨_, _, _, _, W140_All.r29⟩
  · exact ⟨_, _, _, _, W140_All.r30⟩
  · exact ⟨_, _, _, _, W140_All.r31⟩
  · exact ⟨_, _, _, _, W140_All.r32⟩
  · exact ⟨_, _, _, _, W140_All.r33⟩
  · exact ⟨_, _, _, _, W140_All.r34⟩
  · exact ⟨_, _, _, _, W140_All.r35⟩
  · exact ⟨_, _, _, _, W140_All.r36⟩
  · exact ⟨_, _, _, _, W140_All.r37⟩
  · exact ⟨_, _, _, _, W140_All.r38⟩
  · exact ⟨_, _, _, _, W140_All.r39⟩
  · exact ⟨_, _, _, _, W140_All.r40⟩
  · exact ⟨_, _, _, _, W140_All.r41⟩
  · exact ⟨_, _, _, _, W140_All.r42⟩
  · exact ⟨_, _, _, _, W140_All.r43⟩
  · exact ⟨_, _, _, _, W140_All.r44⟩
  · exact ⟨_, _, _, _, W140_All.r45⟩
  · exact ⟨_, _, _, _, W140_All.r46⟩
  · exact ⟨_, _, _, _, W140_All.r47⟩
  · exact ⟨_, _, _, _, W140_All.r48⟩
  · exact ⟨_, _, _, _, W140_All.r49⟩
  · exact ⟨_, _, _, _, W140_All.r50⟩
  · exact ⟨_, _, _, _, W140_All.r51⟩
  · exact ⟨_, _, _, _, W140_All.r52⟩
  · exact ⟨_, _, _, _, W140_All.r53⟩
  · exact ⟨_, _, _, _, W140_All.r54⟩
  · exact ⟨_, _, _, _, W140_All.r55⟩
  · exact ⟨_, _, _, _, W140_All.r56⟩
  · exact ⟨_, _, _, _, W140_All.r57⟩
  · exact ⟨_, _, _, _, W140_All.r58⟩
  · exact ⟨_, _, _, _, W140_All.r59⟩
  · exact ⟨_, _, _, _, W140_All.r60⟩
  · exact ⟨_, _, _, _, W140_All.r61⟩
  · exact ⟨_, _, _, _, W140_All.r62⟩
  · exact ⟨_, _, _, _, W140_All.r63⟩
  · exact ⟨_, _, _, _, W140_All.r64⟩
  · exact ⟨_, _, _, _, W140_All.r65⟩
  · exact ⟨_, _, _, _, W140_All.r66⟩
  · exact ⟨_, _, _, _, W140_All.r67⟩
  · exact ⟨_, _, _, _, W140_All.r68⟩
  · exact ⟨_, _, _, _, W140_All.r69⟩
  · exact ⟨_, _, _, _, W140_All.r70⟩
  · exact ⟨_, _, _, _, W140_All.r71⟩
  · exact ⟨_, _, _, _, W140_All.r72⟩
  · exact ⟨_, _, _, _, W140_All.r73⟩
  · exact ⟨_, _, _, _, W140_All.r74⟩
  · exact ⟨_, _, _, _, W140_All.r75⟩
  · exact ⟨_, _, _, _, W140_All.r76⟩
  · exact ⟨_, _, _, _, W140_All.r77⟩
  · exact ⟨_, _, _, _, W140_All.r78⟩
  · exact ⟨_, _, _, _, W140_All.r79⟩
  · exact ⟨_, _, _, _, W140_All.r80⟩
  · exact ⟨_, _, _, _, W140_All.r81⟩
  · exact ⟨_, _, _, _, W140_All.r82⟩
  · exact ⟨_, _, _, _, W140_All.r83⟩
  · exact ⟨_, _, _, _, W140_All.r84⟩
  · exact ⟨_, _, _, _, W140_All.r85⟩
  · exact ⟨_, _, _, _, W140_All.r86⟩
  · exact ⟨_, _, _, _, W140_All.r87⟩
  · exact ⟨_, _, _, _, W140_All.r88⟩
  · exact ⟨_, _, _, _, W140_All.r89⟩
  · exact ⟨_, _, _, _, W140_All.r90⟩
  · exact ⟨_, _, _, _, W140_All.r91⟩
  · exact ⟨_, _, _, _, W140_All.r92⟩
  · exact ⟨_, _, _, _, W140_All.r93⟩
  · exact ⟨_, _, _, _, W140_All.r94⟩
  · exact ⟨_, _, _, _, W140_All.r95⟩
  · exact ⟨_, _, _, _, W140_All.r96⟩
  · exact ⟨_, _, _, _, W140_All.r97⟩
  · exact ⟨_, _, _, _, W140_All.r98⟩
  · exact ⟨_, _, _, _, W140_All.r99⟩
  · exact ⟨_, _, _, _, W140_All.r100⟩
  · exact ⟨_, _, _, _, W140_All.r101⟩
  · exact ⟨_, _, _, _, W140_All.r102⟩
  · exact ⟨_, _, _, _, W140_All.r103⟩
  · exact ⟨_, _, _, _, W140_All.r104⟩
  · exact ⟨_, _, _, _, W140_All.r105⟩
  · exact ⟨_, _, _, _, W140_All.r106⟩
  · exact ⟨_, _, _, _, W140_All.r107⟩
  · exact ⟨_, _, _, _, W140_All.r108⟩
  · exact ⟨_, _, _, _, W140_All.r109⟩
  · exact ⟨_, _, _, _, W140_All.r110⟩
  · exact ⟨_, _, _, _, W140_All.r111⟩
  · exact ⟨_, _, _, _, W140_All.r112⟩
  · exact ⟨_, _, _, _, W140_All.r113⟩
  · exact ⟨_, _, _, _, W140_All.r114⟩
  · exact ⟨_, _, _, _, W140_All.r115⟩
  · exact ⟨_, _, _, _, W140_All.r116⟩
  · exact ⟨_, _, _, _, W140_All.r117⟩
  · exact ⟨_, _, _, _, W140_All.r118⟩
  · exact ⟨_, _, _, _, W140_All.r119⟩
  · exact ⟨_, _, _, _, W140_All.r120⟩
  · exact ⟨_, _, _, _, W140_All.r121⟩
  · exact ⟨_, _, _, _, W140_All.r122⟩
  · exact ⟨_, _, _, _, W140_All.r123⟩
  · exact ⟨_, _, _, _, W140_All.r124⟩
  · exact ⟨_, _, _, _, W140_All.r125⟩
  · exact ⟨_, _, _, _, W140_All.r126⟩
  · exact ⟨_, _, _, _, W140_All.r127⟩
  · exact ⟨_, _, _, _, W140_All.r128⟩
  · exact ⟨_, _, _, _, W140_All.r129⟩
  · exact ⟨_, _, _, _, W140_All.r130⟩
  · exact ⟨_, _, _, _, W140_All.r131⟩
  · exact ⟨_, _, _, _, W140_All.r132⟩
  · exact ⟨_, _, _, _, W140_All.r133⟩
  · exact ⟨_, _, _, _, W140_All.r134⟩
  · exact ⟨_, _, _, _, W140_All.r135⟩
  · exact ⟨_, _, _, _, W140_All.r136⟩
  · exact ⟨_, _, _, _, W140_All.r137⟩
  · exact ⟨_, _, _, _, W140_All.r138⟩
  · exact (hne139 rfl).elim
  · exact ⟨_, _, _, _, W140_All.r140⟩

end GSW
