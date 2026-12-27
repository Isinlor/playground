<script setup lang="ts">
import { RouterLink } from 'vue-router'
</script>

<template>
  <h2>Krótki spis zasad w grze</h2>
  <ol>
    <li>W grze obowiązuje netykieta - w wielkim skrócie - nie rób drugiemu, co Tobie niemiłe.</li>
    <li>Wielokrotne ataki na jednego gracza w ciągu kilku minut - czyli zwykłe nękanie - są karane.</li>
    <li>
      Wykorzystywanie błędów w grze do zdobycia przewagi nad innymi kończy się najczęściej skasowaniem postaci. Pomoc w
      ich znalezieniu może zostać nagrodzona przyznaniem specjalnej rangi.
    </li>
    <li>Naruszenia prawa możesz zgłaszać książętom - oni najczęściej również wymierzają kary.</li>
    <li>Jeżeli nie zgadzasz się z karą, możesz zaskarżyć decyzję do Sądu Najwyższego Orodlin.</li>
    <li>Zabrania się posiadania więcej niż 1 konta na osobę.</li>
    <li>Więcej informacji na ten temat znajdziesz <RouterLink to="/regulamin">w regulaminie</RouterLink>.</li>
    <li>Jeżeli chcesz grać w tę grę, musisz zaakceptować zasady w niej obowiązujące.</li>
  </ol>
</template>
